# Partition universality at the optimal exponent k − k/Δ and size-Ramsey numbers of cubic graphs below n^{3/2}

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25538898](https://doi.org/10.5281/zenodo.25538898)  
**Source Problem:** [arXiv:2612.15401](https://arxiv.org/abs/2612.15401)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25538898)

Fix integers k, Δ, t ≥ 2. We prove that for every ε > 0 and every n there is a k-uniform hypergraph on O(n) vertices with O(n^{k − k/Δ + ε}) edges such that in every t-colouring of its edges some colour class contains every n-vertex k-graph of maximum degree at most Δ. A counting argument shows that the exponent k − k/Δ cannot be lowered, even without colours. For cubic graphs this gives r̂_t(H) ≤ n^{4/3 + o(1)}, improving the bound n^{3/2 + o(1)} of Draganić and Petrova and of Campos, Dahia, Marciano and Mota; for every Δ ≥ 4 it improves the latter authors' exponent 2 − 2(Δ−1)/(Δ^2+Δ−4) to 2 − 2/Δ + o(1). The host is the k-shadow of a random family of large cliques. We absorb every dense piece of bounded order into one edge of an auxiliary padded uniform hypergraph, so that hypergraph containers, together with Ramsey's theorem inside each clique, control all colourings at once.

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_cubic_size_ramsey_sub_3_2_and_pseudorandom_clique_contraction,
  author       = {Linh V. H. Le},
  title        = {Partition universality at the optimal exponent k − k/Δ and size-Ramsey numbers of cubic graphs below n^(3/2)},
  year         = {2026},
  doi          = {10.5281/zenodo.25538898},
  url          = {https://doi.org/10.5281/zenodo.25538898}
}
```
