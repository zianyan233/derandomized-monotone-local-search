STATUS: SOLVED

**Suggested repository slug** — `derandomized-monotone-local-search`

**Author** — Yuanhongde Wang ([zianyan233](https://github.com/zianyan233)), 15 December 2026.

## Exact conclusion

The [paper](paper/main.pdf) replaces the sampler in generalized monotone local search with a deterministic construction. For every optimizable positive integer extension cost $g$ with $g(0)=1$, the total time, including preprocessing, is $2^{n-\Phi_g(n)}\operatorname{poly}(|B|)$. The sampler uses exponential space. A deterministic extension routine yields a deterministic decision algorithm. For one-sided randomized extension, only the extension calls use random bits. Success probability is at least $1/2$ on yes instances, with no false positives.

The paper also constructs an implicit set problem with $g\equiv1$ for one-sided randomized extension that requires at least $2^{n-1}$ deterministic queries on the empty instance for each $n\ge1$. Thus the randomized-extension hypothesis alone cannot imply the same fully deterministic running time in the general oracle model.

## Provenance

The source paper is Ilan Doron-Arad, Ariel Kulik and Hadas Shachnai, [*You (Almost) Can’t Beat Brute Force for 3-Matroid Intersection*](https://doi.org/10.1137/1.9781611978971.186), SODA 2026, pp. 5151–5171, DOI `10.1137/1.9781611978971.186`.

The open direction quoted in [TARGET.md](TARGET.md) and the preprint comes from the [author-linked full version, arXiv:2412.02217v2, §6, p. 31](https://arxiv.org/pdf/2412.02217v2#page=33), paragraph “Monotone Local Search”. The definition and benchmark are in that version’s §5.1, Definitions 5.1 and 5.4, Theorem 5.5 and equation (7). The [author’s publication list](https://sites.google.com/site/arielkulik/) links the two versions. No claim is made about the wording of the shorter proceedings chapter.

## Verification record

* The [independent referee report](REVIEW.md) records zero unresolved mathematical gaps in the [proof notes](NOTES.md).
* The [exact Python replay](verification/verify.log) passed for all local parameters through block size 10 and all target and sample sizes through universe size 12 with two, three and eight blocks. It also checked 355,921 rate inequalities through $n=160$ and 26,432 short transcript supports through $n=4$.
* The [Lean 4.33.1 and Mathlib v4.33.1 build](lean/build.log) completed with zero errors and zero `sorry`. The six audited theorems in [BlockSearch.lean](lean/BlockSearch.lean) are `split`, `localCover`, `oneProfile`, `combine`, `rate` and `hiddenOracle` in namespace `BlockSearch`. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The finite mathematical core is formalized. The machine implementation, probability and adaptive transcript arguments are in the written proof.

## Verification commands

From the repository root in Bash, with Python 3, Elan and pdfLaTeX available, run

```bash
set -eo pipefail
python3 verification/verify.py | diff -u verification/verify.log -
./lean/locked.sh
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' lean/build.log)" -eq 6
test "$(grep -c 'depends on axioms:' lean/build.log)" -eq 6
if grep -nw 'sorry' lean/BlockSearch.lean; then exit 1; fi
(
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
  python3 -c 'from pathlib import Path; [Path("main." + e).unlink(missing_ok=True) for e in ("aux", "log", "out")]'
)
```

The [build wrapper](lean/locked.sh) holds the shared Lean build lock and writes the build and axiom audit to `lean/build.log`. For an initial dependency download, `./lean/locked.sh exe cache get` can populate the Mathlib cache.
