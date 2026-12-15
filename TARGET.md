# Source and scope of the open problem

Ilan Doron-Arad, Ariel Kulik and Hadas Shachnai, [*You (Almost) Can’t Beat Brute Force for 3-Matroid Intersection*](https://doi.org/10.1137/1.9781611978971.186), Proceedings of the 2026 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), pp. 5151–5171. [SIAM accepted papers](https://www.siam.org/conferences-events/past-event-archive/soda26/program/accepted-papers/) and [publisher record and abstract](https://epubs.siam.org/doi/abs/10.1137/1.9781611978971.186?download=true) confirm the work and its generalization of monotone local search to arbitrary parameter costs.

[Authors’ full text, arXiv:2412.02217v2](https://arxiv.org/pdf/2412.02217v2#page=33), §6, “Discussion and Open Problems”, unnumbered paragraph “Monotone Local Search”, printed p. 31, PDF p. 33. The verbatim open direction, retaining the typo, is

> Thus, obtaining a useful derandomized algorithm for our generalization is an interesting direction for futue work.

The definition of extension and the benchmark are in §5.1, Definition 5.1, Definition 5.4 and Theorem 5.5, Eq. (7). The objective is to preserve the bound $2^{n-\Phi_g(n)}\operatorname{poly}(|B|)$ for arbitrary optimizable $g$ with $g(0)=1$, including superexponential costs. The proof separates randomness in the reduction from randomness in an extension routine. It covers the one-sided randomized extension allowed by the paper in its oracle Turing machine model.

## Provenance

[Coauthor Ariel Kulik’s publication list](https://sites.google.com/site/arielkulik/) links this DOI and arXiv:2412.02217 as the two versions of the same SODA 2026 entry. The full-text PDF checked has SHA-256
`72731aaa3cc431a5eca9112304c1d27c741b2cffa2e7fd3e40608492c302fa77`.
The [TeX source](https://arxiv.org/src/2412.02217v2) includes the paragraph in `discussion.tex`, lines 13–14, included unconditionally from `main.tex` in §6. The SHA-256 of `discussion.tex` is `efb0aadbf368c1a922786fd25dbaece3a346f967451dccbcc06ce31e4aa0e85b`.

The SIAM abstract is publicly accessible. [OpenAlex](https://api.openalex.org/works/W7119145811) distinguishes the closed published version from the public arXiv manuscript. [Crossref](https://api.crossref.org/works/10.1137/1.9781611978971.186) points to SIAM for the version of record. I have not independently verified the open paragraph in SIAM's shorter typeset chapter. Its location and quotation above refer to the authors’ full version only.

## Deduplication and literature check

Checked the 122-entry local list and the available peer target files. No match for this paper or derandomization problem. No targets for lanes 01–06 or 11–12 were mounted here. Searches through 15 December 2026 included the paper title, the author names with “derandomization”, “generalized monotone local search”, “set-inclusion families”, “polynomial overhead” and “3-matroid intersection”. I found no solution to this precise direction.

* [Fomin, Gaspers, Lokshtanov and Saurabh](https://arxiv.org/abs/1512.01621) give the original subexponential overhead construction for single-exponential extension costs.
* [Monotone Local Search with Sample-Dependent Running Times](https://arxiv.org/abs/2611.01774), §9, treats a different cost model. Its polynomial-space balanced families in Theorem 9.6 still incur a subexponential factor. The model here allows exponential space and charges for preprocessing.
