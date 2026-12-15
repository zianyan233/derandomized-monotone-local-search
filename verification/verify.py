#!/usr/bin/env python3
"""Exact replay of the block construction, the rate comparison, and oracle collision."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("run without -O, since verification uses assertions")


@lru_cache(None)
def layer(n, k):
    return tuple(sum(1 << j for j in s) for s in combinations(range(n), k))


@lru_cache(None)
def local(b, p, i):
    candidates = layer(b, i)
    residual = list(layer(b, p))
    N, D = comb(b, i), comb(p, i)
    q = (N+D-1)//D
    result = []
    for _ in range(b+1):
        u = len(residual)
        for _ in range(q):
            if not residual:
                break
            counts = [sum(x & s == x for s in residual) for x in candidates]
            assert sum(counts) == len(residual)*D
            x = candidates[counts.index(max(counts))]
            result.append(x)
            residual = [s for s in residual if x & s != x]
        assert 2*len(residual) <= u
        if not residual:
            break
    assert not residual and len(result)*D <= 2*(b+1)*N
    assert all(any(x & s == x for x in result) for s in layer(b, p))
    return tuple(result)


@lru_cache(None)
def allocate(sizes, profile, t):
    """Split off one block at a time by the two-block ratio inequality."""
    assert 0 <= t <= sum(profile)
    if len(sizes) == 1:
        return (t,)
    a, b = sizes[0], sum(sizes[1:])
    p, q = profile[0], sum(profile[1:])
    rows = [(comb(a, i)*comb(b, t-i), comb(p, i)*comb(q, t-i), i)
            for i in range(t+1)]
    assert sum(r[0] for r in rows) == comb(a+b, t)
    assert sum(r[1] for r in rows) == comb(p+q, t)
    ratio, i = min((Fraction(u, v), i) for u, v, i in rows if v)
    assert ratio <= Fraction(comb(a+b, t), comb(p+q, t))
    return (i,) + allocate(sizes[1:], profile[1:], t-i)


def global_test(n, blocks):
    sizes = tuple(n//blocks + int(j < n % blocks) for j in range(blocks))
    starts = [sum(sizes[:j]) for j in range(blocks)]
    covers = {(k, t): set() for k in range(n+1) for t in range(k+1)}
    profiles = outputs = 0
    for pp in product(*(range(b+1) for b in sizes)):
        k = sum(pp)
        for t in range(k+1):
            profiles += 1
            ii = allocate(sizes, pp, t)
            assert sum(ii) == t and all(0 <= i <= p for i, p in zip(ii, pp))
            top = prod(comb(b, i) for b, i in zip(sizes, ii))
            bot = prod(comb(p, i) for p, i in zip(pp, ii))
            assert top*comb(k, t) <= bot*comb(n, t)
            lists = [local(b, p, i) for b, p, i in zip(sizes, pp, ii)]
            assert prod(map(len, lists))*comb(k, t) <= (
                prod(2*(b+1) for b in sizes)*comb(n, t))
            for members in product(*lists):
                x = sum(m << j for m, j in zip(members, starts))
                assert x.bit_count() == t and x < 1 << n
                covers[k, t].add(x)
                outputs += 1
    hits = 0
    for (k, t), seeds in covers.items():
        # Cross-check via the target's own t-subsets, independent of the profile split.
        for s in layer(n, k):
            positions = [j for j in range(n) if s >> j & 1]
            assert any(sum(1 << j for j in z) in seeds for z in combinations(positions, t))
            hits += 1
    return profiles, outputs, hits


def benchmark(limit):
    # Cross-multiply the bounds for every d and k. The unknown cost g(d) cancels
    # for k >= d. For k < d the smallest possible cost g(d) = 1 is the worst.
    checks = 0
    for n in range(limit+1):
        row = [comb(n, k) for k in range(n+1)]
        for d in range(n//4+1):
            a, b = 2**n * (4*d)**d, n**d
            assert 2**(3*((n+7)//8))*b <= 8*a
            for k in range(n+1):
                t = max(0, k-d)
                v = comb(k, t)
                if k >= d:
                    assert row[t]*comb(n+d, d) == v*comb(n+d, k)
                assert row[t]*b <= a*v
                checks += 1
    return checks


def oracle_test(n):
    # Every possible support of first arguments of a short all-zero transcript.
    # The test covers all channels for each such argument simultaneously.
    U = tuple(range(1 << n))
    half = 1 << (n-1)
    checked = 0
    for size in range(half):
        for used in combinations(U, size):
            free = [s for s in U if s not in used]
            witness, marked = free[-1], set(free[:half])
            def query(s, j):
                if j == 1:
                    return int(s == witness)
                if j == 2:
                    return int(s in marked)
                return int(s in marked) * ((witness >> (j-3)) & 1)
            assert all(not query(s, j) for s in used for j in range(1, n+3))
            recovered = [sum(query(s, j+3) << j for j in range(n))
                         for s in U if query(s, 2)]
            assert recovered == [witness]*half
            checked += 1
    return checked


def main():
    for b in range(11):
        for p in range(b+1):
            for i in range(p+1):
                local(b, p, i)
    print('Local greedy covers, all b <= 10:', local.cache_info().currsize)
    for blocks, end in [(2, 12), (3, 12), (8, 12)]:
        logs = [global_test(n, blocks) for n in range(end+1)]
        print(f'Blocks={blocks}, all n <= {end}, profiles / outputs / target checks:',
              *map(sum, zip(*logs)))
    print('Rate inequalities and precomputation bound, all n <= 160:', benchmark(160))
    print('All short transcript supports, 1 <= n <= 4:', sum(map(oracle_test, range(1, 5))))
    print('PASS (integer and rational arithmetic)')


if __name__ == '__main__':
    main()
