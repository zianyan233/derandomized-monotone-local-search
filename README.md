# Deterministic Sampling for Generalized Monotone Local Search

**Yuanhongde Wang** · [zianyan233](https://github.com/zianyan233) · Independent preprint · 15 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof notes](NOTES.md) · [Referee report](REVIEW.md) · [Lean](lean/BlockSearch.lean) · [Exact checks](verification/verify.py)

## Result

Generalized monotone local search guesses part of a solution and asks an extension routine to complete it. We replace the random guesses with a deterministic list. For every optimizable extension cost $g$ with $g(0)=1$, the running time, including preprocessing, is

$$
2^{n-\Phi_g(n)}\operatorname{poly}(|B|).
$$

Here $n$ is the ground-set size, $B$ is the instance encoding, and $\Phi_g$ is the saving in Theorem 5.5 of the [authors’ full version](https://arxiv.org/pdf/2412.02217v2#page=21). The sampler uses **exponential space**.

| Extension routine | Guarantee |
| --- | --- |
| Deterministic | The entire algorithm is deterministic. |
| One-sided randomized | Only extension calls use random bits. The algorithm finds a solution with probability at least $1/2$ when one exists and has no false positives. |

A general oracle example with $g\equiv1$ requires at least $2^{n-1}$ queries from any correct deterministic decision algorithm. This rules out removing all randomness under the randomized-extension hypothesis alone. The example concerns the general implicit set model and gives no lower bound specific to 3-matroid intersection.

## Source of the question

Ilan Doron-Arad, Ariel Kulik and Hadas Shachnai, [*You (Almost) Can’t Beat Brute Force for 3-Matroid Intersection*](https://doi.org/10.1137/1.9781611978971.186), SODA 2026, pp. 5151–5171, DOI `10.1137/1.9781611978971.186`.

The following open direction is quoted verbatim from the [author-linked full version, arXiv:2412.02217v2, §6, p. 31](https://arxiv.org/pdf/2412.02217v2#page=33), under “Monotone Local Search”. The spelling is original.

> Thus, obtaining a useful derandomized algorithm for our generalization is an interesting direction for futue work.

The section and page numbers refer to that full version. [Source details](TARGET.md) include the author’s publication list, version identifiers and literature check. The SODA citation identifies the source paper. This repository contains an independent solution.

## Why eight blocks suffice

Every $k$-set should contain a listed $t$-set. Counting gives a lower bound of $\binom nt/\binom kt$ samples. We build greedy covers separately on eight blocks. For each possible distribution of the $k$ target elements across the blocks, a weighted average gives a split of the $t$ sample elements whose product of local ratios is at most the global ratio. Eight blocks give polynomially many distributions and keep the time to construct the local tables within the stated bound.

## Reproduction

Run these commands from the repository root. Python 3.10 or later needs only its standard library. The Lean project uses Elan, Lean 4.33.1 and Mathlib v4.33.1. The first run may download the toolchain and dependencies.

```bash
set -eo pipefail
python3 verification/verify.py | diff -u verification/verify.log -
./lean/locked.sh
```

The wrapper serializes builds using the shared directory lock and records the build and `#print axioms` output in [lean/build.log](lean/build.log). A clean checkout can prime the Mathlib cache with `./lean/locked.sh exe cache get` before building.

| Evidence | Scope |
| --- | --- |
| [Lean source](lean/BlockSearch.lean) | Six audited theorems cover local construction, split selection, composition, the cost comparison and the hidden witness and seeds. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| [Python log](verification/verify.log) | Exact finite checks of greedy covers, product lists, running-time inequalities and oracle transcripts. |
| [Written proof](paper/main.pdf) | Includes machine costs, probability of success and the adaptive query argument. These steps are outside the Lean formalization. |
| [Independent adversarial review](REVIEW.md) | Checks the proof in [NOTES.md](NOTES.md), including the quantifiers, preprocessing and the scope of the lower bound. |

To rebuild the paper with pdfLaTeX, use two passes for the internal links and references.

```bash
(
  set -e
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex
  python3 -c 'from pathlib import Path; [Path("main." + e).unlink(missing_ok=True) for e in ("aux", "log", "out")]'
)
```

## Citation and license

Yuanhongde Wang. *Deterministic Sampling for Generalized Monotone Local Search*. Independent preprint, 2026. See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).
