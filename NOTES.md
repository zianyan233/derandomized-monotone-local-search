# Deterministic sampling for generalized monotone local search

These proof notes accompany the [paper](paper/main.pdf). The open direction is quoted from the [author-linked full version, §6, p. 31](https://arxiv.org/pdf/2412.02217v2#page=33) of the [SODA 2026 paper](https://doi.org/10.1137/1.9781611978971.186).

## Result

Consider the implicit set problems and exact-size extension routines of Doron-Arad, Kulik and Shachnai (SODA 2026, [authors’ full version](https://arxiv.org/pdf/2412.02217v2#page=19), §§5.1 and 6). The sampler admits a **deterministic** replacement with polynomial overhead in the running time of Theorem 5.5, including preprocessing. A deterministic extension routine gives a deterministic algorithm. With the paper's allowed one-sided randomized routine only that routine needs randomness. In this latter generality a fully deterministic speedup is impossible in the stated oracle model.

Write $E$ for the ground set of size $n$, $B$ for the instance encoding, and $\mathcal F\subseteq 2^E$ for its implicitly given family. As in the source, listing $E$ and checking family membership cost polynomial time in $|B|$ using its oracle. An extension call on $(X,d)$ must find a disjoint $d$-set $Y$ with $X\cup Y\in\mathcal F$ when possible, or report failure. It takes $g(d)\operatorname{poly}(|B|)$ time, with positive integer costs and $g(0)=1$. At zero one can just test membership. The randomized version never gives an invalid witness and succeeds with probability at least $1/2$ when an extension exists.

We follow Definition 5.1, Algorithm 1 and Claim 5.21. Two slips in the surrounding prose of §5.1 put $X$ inside $\mathcal F$ and call the answer an extension of itself. The algorithm samples $X\subseteq E$ and the answer extends $X$. For a call with $d>n$, reject immediately. In canonical binary it suffices to inspect at most one digit beyond the length of $n$, so the cost stays polynomial even for the constant cost function.

Set $R(n,k,t)=\binom nt/\binom kt$ for $0\le t\le k\le n$. Our bound, suppressing factors polynomial in the encoding length, is
$$
 2^{3\lceil n/8\rceil}+\sum_{k=0}^n\min_{0\le t\le k} R(n,k,t)g(k-t).
$$
Only the ability to find a minimizing $t$ in polynomial time is needed, exactly Definition 5.4. No value of $g$ need be printed. Space for the sampler is exponential. All time bounds below use ordinary multitape oracle Turing machines.

## Local covers

On a block of $b$ elements, let the targets be all $p$-sets and the samples all $i$-sets, where $0\le i\le p\le b$. Let $N=\binom bi$, $D=\binom pi$ and $q=\lceil N/D\rceil$. At each step choose the first sample (in a fixed order) contained in the largest number of remaining targets. Delete those targets. Each remaining target contains exactly $D$ possible samples. With $u$ targets left the next choice removes at least $uD/N$ by double counting.

A batch of $q$ steps at least halves the remaining count. Indeed if the batch begins at $u$ and ends at $r$, each step removes at least $rD/N$, so $(u-r)N\ge q rD\ge rN$. Stop early if there are no targets. Starting with at most $2^b$ targets, $b+1$ batches suffice, and at most $2(b+1)N/D$ samples are selected since $N/D\ge1$. This includes the empty block. The algorithm uses at most $2^b$ nonempty deletion steps since each deletes at least one target. A step can enumerate at most $2^b$ samples and scan and rewind a list of at most $2^b$ targets per sample, marking deletions with one further pass. This costs $8^b\operatorname{poly}(b+1)$ time overall, including constructing the lists. It uses no random-access assumption.

## Combining blocks

Fix eight disjoint blocks with sizes differing by at most one, allowing empty blocks. Precompute all local covers for all parameters in each block. For a given $(k,t)$, enumerate all feasible profiles $p_1+\cdots+p_8=k$, $0\le p_j\le b_j$. There are at most $(n+1)^7$. For each such profile choose $i_1+\cdots+i_8=t$ with $0\le i_j\le p_j$ minimizing
$$
 \prod_j \binom{b_j}{i_j}\bigg/\prod_j \binom{p_j}{i_j}.
$$
The minimum is at most $R(n,k,t)$. In fact, on the indicated set of splits, the denominators sum to $\binom kt$ by counting $t$-subsets of a fixed target. The numerators sum to at most $\binom nt$ by counting $t$-subsets of the universe and omitting inadmissible splits. Averaging the ratios with denominator weights proves the claim. Equivalently, apply binary splitting seven times to the fixed profile, separating the next block from the suffix. Each ratio is replaced by two whose product is at most the old one. These computations use polynomially many operations on integers of $O(n+1)$ bits.

Enumerate all unions of one local sample from each chosen cover. Each union has size $t$. For every $k$-set its profile is considered, and in that profile each block has some chosen sample inside the target's intersection with the block. Their union is a hit. For each profile the number of outputs, even counting repetitions, is at most
$$
 \left(\prod_j 2(b_j+1)\right) R(n,k,t).
$$
Multiply this by the polynomial number of profiles. For each profile, copying the eight lists onto separate work tapes can be charged to preprocessing times a polynomial. Enumerate their product by nested scans, rewinding an inner list only after a full pass. No list is empty, so each level scans at most the output count in records, up to a constant for rewinds. Each record costs polynomial time. Reinitializing an extension routine's tapes costs at most a constant times its time plus polynomial setup. This proves the claimed bound by running the construction for every $k$ at a minimizing $t$, calling the extension routine on each union with $d=k-t$. A yes instance has a hit on a fixed solution, so even one call per union suffices for the one-sided guarantee. No instance can produce a false witness. No closure assumption on $\mathcal F$ is used.

## Comparison with the exact benchmark

We read Eq. (7) with a zero option, consistently with $g(0)=1$ and the optimizer in Definition 5.4. Section 2 uses positive naturals. If that convention excludes zero from (7), adding the option only strengthens the bound for $n\ge4$ and supplies a convention for smaller $n$. With this convention $2^{n-\Phi_g(n)}$ is the minimum over $0\le d\le n/4$ of
$$
 2^n (4d/n)^d g(d),
$$
with the zero option interpreted as $2^n$. The case $n=0$ is immediate. For $d=0$, choose $t=k$. For $d\ge1$ with $k\ge d$ take $t=k-d$ and use cancellation of factorials to get
$$
 R(n,k,k-d)=\binom{n+d}k/\binom{n+d}d
 \le 2^{n+d}(d/n)^d.
$$
Indeed the denominator is $\prod_{j=1}^d (n+j)/j\ge(n/d)^d$. For $k<d$, take $t=k$. Then $\binom nk\le\binom nd$, and
$$
 \binom n{2d}/\binom nd
 =\prod_{j=1}^d\frac{n-2d+j}{d+j}
 \ge (n/(4d))^d.
$$
Since $\binom n{2d}\le 2^n$ and $g(d)\ge1$, every layer's optimum is bounded by every benchmark option. Finally $\log_2 x\le x$ for $x\ge1$, so $d\log_2(n/(4d))\le n/4$. The benchmark is at least $2^{3n/4}$, absorbing preprocessing. This proves the full exponent in Theorem 5.5. For example $g(d)=c^{d^2}$ for a fixed integer $c\ge2$ allows $d=\lfloor\log_2 n/(2\log_2 c)\rfloor$, giving $2^{n-\Omega(\log^2 n)}$ times $\operatorname{poly}(|B|)$. If $|B|$ is polynomial in $n$, as for the source matroid encoding, this factor can be absorbed in the exponent.

## Why the extension routine matters

There is an implicit set problem with a one-sided extension routine of cost $g\equiv1$ and no deterministic $o(2^n)$-time algorithm. Give every size-$n$ instance the same encoding $1^n$ and universe $[n]$, $n\ge1$. Use channel 1 of the paper's oracle on $(S,j)$ for membership of $S$. In the empty instance every bit is zero. Each yes instance has a singleton family $\{W\}$ and at least $2^{n-1}$ marked seeds among the $2^n$ subsets $S$. Channel 2 indicates whether $S$ is marked, and channels $3,\ldots,n+2$ on a marked seed give the incidence vector of $W$. All other bits are zero. This satisfies both polynomial computability requirements. A uniform seed recovers the unique witness with probability at least half on a yes instance. Checking containment and the exact missing size then gives a valid extension whenever one exists, with the required probability. Use membership at distance zero.

Answer a deterministic algorithm's queries as in the empty instance. If fewer than $2^{n-1}$ queries are made, choose a witness never used as a first argument and mark any $2^{n-1}$ unused first arguments. The transcript on this yes instance is identical, including for adaptive queries. Correctness therefore requires at least $2^{n-1}$ queries on the empty instance. For $g=1$, taking $d=\lfloor n/8\rfloor$ gives $\Phi_g(n)\ge\lfloor n/8\rfloor$. Hence the theorem with all randomness removed under its original randomized-extension hypothesis would contradict this lower bound. The obstruction is internal to randomized extension. The sampling step itself has the deterministic replacement proved above.
