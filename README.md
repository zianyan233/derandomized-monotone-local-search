# Deterministic Sampling for Generalized Monotone Local Search

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25224543.svg)](https://doi.org/10.5281/zenodo.25224543)

By Yuanhongde Wang ([ORCID](https://orcid.org/0009-0002-0915-1481)) · Independent preprint · 15 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification and scope](STATUS.md) · [Citation](CITATION.cff) · [MIT license](LICENSE)

**Problem source:** [SODA 2026 · Doron-Arad, Kulik and Shachnai, full version §6, “Monotone Local Search”, p. 31 (PDF p. 33)](https://arxiv.org/pdf/2412.02217v2#page=33). The open direction appears in the authors’ full version of [*You (Almost) Can’t Beat Brute Force for 3-Matroid Intersection*](https://doi.org/10.1137/1.9781611978971.186), not a numbered conjecture. SODA is the venue of the source paper, not this preprint.

For every optimizable positive integer extension cost $g$ with $g(0)=1$, a deterministic sampler preserves the running time $2^{n-\Phi_g(n)}\operatorname{poly}(|B|)$ of [Theorem 5.5, equation (7)](https://arxiv.org/pdf/2412.02217v2#page=21), including preprocessing. The construction splits the universe into eight blocks, builds small local covers and chooses the sample sizes by averaging. It uses **exponential space**.

With deterministic extension the entire search is deterministic. With one-sided randomized extension, only the extension calls use randomness. The search succeeds with probability at least $1/2$ on yes instances and has no false positives. A separate oracle example with $g\equiv1$ requires at least $2^{n-1}$ deterministic queries. This lower bound concerns the general implicit set model, not 3-matroid intersection.

AI tools assisted research, writing, formalization and internal checks. This preprint has not been externally peer reviewed.
