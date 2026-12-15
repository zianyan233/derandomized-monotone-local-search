# Source and verification

[SODA 2026 · Doron-Arad, Kulik and Shachnai, full version §6, “Monotone Local Search”, p. 31 (PDF p. 33)](https://arxiv.org/pdf/2412.02217v2#page=33) is the unnumbered paragraph in “Discussion and Open Problems” in arXiv:2412.02217v2. Its definitions and benchmark are in §5.1, Definitions 5.1 and 5.4 and [Theorem 5.5, equation (7)](https://arxiv.org/pdf/2412.02217v2#page=21). These page references apply to the full version. The [SODA chapter](https://doi.org/10.1137/1.9781611978971.186) spans pp. 5151–5171.

The product construction for covering designs goes back to [Gordon, Kuperberg and Patashnik, §5](https://arxiv.org/pdf/math/9502238#page=3). Here a weighted split and a constant block count bring preprocessing within the generalized search time bound. The [earlier manuscript and code](https://github.com/zianyan233/derandomized-monotone-local-search/tree/80521aebaa8211cf59a82ae7945a98bdec038d17) are credited to Yuanhongde Wang under the [MIT license](LICENSE).

## What was checked

The [Lean probe](lean/Probe.lean) checks six declarations in the `BlockSearch` namespace:

- [BlockSplit](lean/BlockSplit.lean): `split` selects a two-block split by binomial averaging.
- [BlockCover](lean/BlockCover.lean): `localCover` bounds a finite cover; `hiddenOracle` gives a witness and a large seed set avoiding a short list of queried subsets.
- [BlockJoin](lean/BlockJoin.lean): `oneProfile` and `combine` give the cover and size bounds for one profile and for two disjoint blocks.
- [BlockRate](lean/BlockRate.lean): `rate` gives the cross-multiplied layer inequality.

All four modules and the probe passed direct Lean 4.33.1 checks with warnings treated as errors. The [six axiom reports](lean/axioms.log) list only `propext`, `Classical.choice` and `Quot.sound`. Mathlib v4.33.1 is [pinned](lean/lake-manifest.json) at `0df444a360eaa60ab8c11dca51a86af692955474`. The [paper](paper/main.pdf) supplies the eight-block implementation, machine costs, success probability and adaptive transcript argument. These steps are not formalized.

The [exact Python replay](verification/verify.py) checks 286 local parameter triples, every sample and target size through universe size 12 for two, three and eight blocks, 355,921 rate inequalities through size 160 and 26,432 short transcript supports through size four. The [results](verification/verify.log) are finite checks, not a proof for arbitrary sizes.

## Reproduction

From the repository root, use Bash, Python 3.10 or later (standard library), Elan and pdfLaTeX. Check the distributed files before regenerating the PDF. The initial dependency download needs network access.

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

AI tools assisted research, writing, formalization and internal checks. This preprint has not been externally peer reviewed.
