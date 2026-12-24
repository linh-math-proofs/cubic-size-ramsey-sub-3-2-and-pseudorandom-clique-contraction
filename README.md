# Partition universality at the optimal exponent k − k/Δ and size-Ramsey numbers of cubic graphs below n^{3/2}

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25538898](https://doi.org/10.5281/zenodo.25538898)  
**Source Problem:** [arXiv:2612.15401](https://arxiv.org/abs/2612.15401)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25538898)

Under four hypergraph hypotheses, stated in Lean as explicit assumptions (the Rödl–Schacht regularity and counting lemmas, the Cooley–Fountoulakis–Kühn–Osthus extension lemma, and the Kohayakawa–Rödl–Skokan dense counting and extension lemmas), the checked Lean theorem gives a polynomial saving below exponent 3/2 for size-Ramsey numbers of graphs of maximum degree at most three: for every t ≥ 2 there are c > 0 and n₀ such that for each graph H with n ≥ n₀ vertices and maximum degree at most three, some host graph G with at most n^{3/2 − c} edges has a monochromatic copy of H in every t-colouring of its edges. The host G may depend on the target graph H. The Challenge asserts only that a positive saving c exists; the Solution uses c = 1/44 as its witness, building for each such H a host with O_t(n^{16/11}(log n)^2) edges. The accompanying manuscript proves more, in prose only (not formalized in Lean). Extending the random-clique result of the companion note for k ≥ 3 to all k ≥ 2, it proves an optimal partition-universality theorem: for fixed k, Δ, t ≥ 2, every ε > 0 and every n there is a k-uniform hypergraph on O(n) vertices with O(n^{k − k/Δ + ε}) edges such that in every t-colouring of its edges some colour class contains every n-vertex k-graph of maximum degree at most Δ, and a counting argument shows that the exponent k − k/Δ cannot be lowered. For cubic graphs the manuscript obtains the exponent 4/3, r̂_t(H) ≤ n^{4/3 + o(1)}, improving the bound n^{3/2 + o(1)} of Draganić and Petrova and of Campos, Dahia, Marciano and Mota; for every Δ ≥ 4 it improves the latter authors' exponent 2 − 2(Δ−1)/(Δ^2+Δ−4) to 2 − 2/Δ + o(1). The host is the k-shadow of a random family of large cliques: every dense piece of bounded order is absorbed into one edge of an auxiliary padded uniform hypergraph, so that hypergraph containers, together with Ramsey's theorem inside each clique, control all colourings at once.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 57 Lean modules (15,045 lines total), including the 342-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (342 lines, SHA-256 `b893f5468f24dfb5…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks the proof modules. The checked theorem is an implication: `CubicSize.main_target` takes the four external hypotheses `RodlSchachtRegularity`, `RodlSchachtCounting`, `CFKOExtension` and `KRSDenseCountingExtension` as explicit `Prop` arguments, and Lean's kernel checks only that they imply the conclusion. To use the result as an unconditional size-Ramsey bound, a reader must also establish, as a mathematical obligation outside Lean, that these exact Lean formulations are true (for example, that each follows from the cited published theorem it restates). The conclusion `SubThreeHalves` asserts that some saving `c > 0` exists; the Solution uses `c = 1/44` as its witness.

| declaration | role | module |
|---|---|---|
| `CubicSize.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `CubicSize.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `CubicSize.answer` | answer = true: the polynomial-saving statement SubThreeHalves holds (rather than its negation) |
| `CubicSize.SubThreeHalves` | Challenge statement: ∀ t ≥ 2 ∃ c > 0 ∃ n₀ ∀ n ≥ n₀, r̂_t(H) ≤ n^{3/2−c} for every n-vertex H with Δ(H) ≤ 3 (the saving c is existential; the Solution's witness is c = 1/44, as in Corollary 1.2(a)) |
| `CubicSize.RamseyArrow` | G → (H)_t |
| `CubicSize.SizeRamseyLE` | r̂_t(H) ≤ m |
| `CubicSize.MaxDegLE` | Δ(H) ≤ Δ |
| `CubicSize.RodlSchachtRegularity` | Rödl–Schacht strong regularity lemma [RS2007, Theorem 17] (hypothesis) |
| `CubicSize.RodlSchachtCounting` | Rödl–Schacht counting lemma for regular complexes [RS2007b] (hypothesis) |
| `CubicSize.CFKOExtension` | CFKO extension lemma [CFKO2009, Section 4] (hypothesis) |
| `CubicSize.KRSDenseCountingExtension` | Kohayakawa–Rödl–Skokan dense counting and extension lemmas [KRS2002] (hypothesis) |
| `CubicSize.lift` | Lemma 2.1 (the lift H ↦ H^(16)) for subcubic graphs |
| `CubicSize.supersat` | [Le2026Hypergraph, Theorem 2.2] (avoiding supersaturation), used inside Theorem 3.1 |
| `CubicSize.camposCheng` | Campos–Cheng container lemma [CC2026, Theorem 1.1] |
| `CubicSize.coverWeight_supersat` | [Le2026Hypergraph, Lemma 3.1] (cover weight to sparse avoided family), used inside Theorem 3.1 |
| `CubicSize.multiScale` | Theorem 3.1 ([Le2026Hypergraph, Theorem 1.1] with k := r, F := K_r^(r): containers for H^(r_0)) |
| `CubicSize.ramsey_exists` | q = R_t(r_0) exists (Ramsey's theorem) |
| `CubicSize.percolation` | Theorem 1.3 at (k, Δ, s, θ) = (2, 3, 6, 11/6): host with ≤ K_t n^{16/11}(log n)^2 edges and G → (H)_t |
| `CubicSize.exponent_bound` | K n^{16/11}(log n)^2 ≤ n^{3/2−1/44} for large n |
| `CubicSize.main_target` | Under the four hypotheses: answer = true and SubThreeHalves, proved with c = 1/44, i.e. r̂_t(H) ≤ n^{3/2−1/44} as in Corollary 1.2(a) |

**Scope:** CubicSize.main_target proves, conditional on four cited theorems stated as explicit Prop hypotheses (RodlSchachtRegularity, RodlSchachtCounting, CFKOExtension, KRSDenseCountingExtension), the statement `if answer then SubThreeHalves else ¬ SubThreeHalves` with answer = true. SubThreeHalves, fixed in Challenge.lean, says: for every t ≥ 2 there exist a saving c > 0 and n₀ such that every n-vertex graph H with Δ(H) ≤ 3 and n ≥ n₀ satisfies r̂_t(H) ≤ n^{3/2−c}, i.e. some graph G, which may depend on H, has at most n^{3/2−c} edges and G → (H)_t. The Challenge quantifies existentially over the saving c; the Solution uses c = 1/44 as its witness, which is the bound r̂_t(H) ≤ n^{3/2−1/44} of Corollary 1.2(a) of the manuscript. The proof follows the manuscript at (k, Δ, s, θ) = (2, 3, 6, 11/6), r₀ = 16: the lift (Lemma 2.1), the imported container theorem (Theorem 3.1 = [Le2026Hypergraph, Theorem 1.1], with its supporting Proposition 2.1, Theorem 2.2 and Lemma 3.1 there, including the Campos–Cheng container lemma, all proved in Lean), and the clique-percolation argument (Section 4, proof of Theorem 1.3) give for each H a host with at most K_t n^{16/11}(log n)^2 edges, and 16/11 < 65/44. The manuscript's Theorem 1.3 for general (k, Δ, s, θ), Theorem 1.1 (optimal partition-universality exponent k − k/Δ), the cubic exponent 4/3 of Corollary 1.2(a), Corollary 1.2(b), Remark 5.1, Proposition 5.2 and Proposition 6.1 are not formalized.

**Mechanization boundary:** Lean-verified (standard axioms only) for the conditional cubic statement SubThreeHalves (Solution witness c = 1/44, the bound r̂_t(H) ≤ n^{3/2−1/44} of Corollary 1.2(a)), conditional on four cited theorems taken as explicit hypotheses: the Rödl–Schacht strong hypergraph regularity lemma (Combin. Probab. Comput. 2007, Theorem 17), the Rödl–Schacht counting lemma (Combin. Probab. Comput. 2007), the Cooley–Fountoulakis–Kühn–Osthus extension lemma (Combinatorica 2009, Section 4), and the Kohayakawa–Rödl–Skokan dense counting and extension lemmas (J. Combin. Theory Ser. A 2002). Lean's kernel checks the implication from these four hypotheses to the conclusion. Using the result as an unconditional size-Ramsey bound additionally requires the mathematical (not kernel-checked) obligation of justifying that the exact Lean formulations RodlSchachtRegularity, RodlSchachtCounting, CFKOExtension and KRSDenseCountingExtension in Challenge.lean are true, for example by checking that each follows from the cited published theorem. The Campos–Cheng container lemma, Ramsey's theorem, Hoeffding bounds, the lift, supersaturation, containers and the percolation union bound are proved in Lean for this case. The manuscript's general theorem for all (k, Δ, s, θ), the optimal exponent k − k/Δ, the cubic exponent 4/3, the counting lower bound (cited from Alon–Capalbo–Kohayakawa–Rödl–Ruciński–Szemerédi and Nenadov), the non-regular density comparison and the fixed-clique-size obstruction (which also uses biregular graphs of large girth, Füredi–Lazebnik–Seress–Ustimenko–Woldar 1995) are proved in prose only.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=57 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `b893f5468f24dfb5…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction
cd cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms CubicSize.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BinomialWeight.lean`](BinomialWeight.lean), [`CamposCheng.lean`](CamposCheng.lean), [`CaseCCount.lean`](CaseCCount.lean), [`CaseCDefs.lean`](CaseCDefs.lean), [`CaseCFiberA.lean`](CaseCFiberA.lean), [`CaseCFiberB.lean`](CaseCFiberB.lean), +49 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

**Conditional result.** What the kernel certifies is the implication from the four explicit hypotheses `RodlSchachtRegularity`, `RodlSchachtCounting`, `CFKOExtension` and `KRSDenseCountingExtension` (restating the Rödl–Schacht regularity and counting lemmas, the Cooley–Fountoulakis–Kühn–Osthus extension lemma, and the Kohayakawa–Rödl–Skokan dense counting and extension lemmas) to `SubThreeHalves`. Reading it as an unconditional bound additionally requires justifying that these four Lean formulations hold; that obligation is mathematical and is not discharged by Lean, Comparator, or the anti-cheating scan.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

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
