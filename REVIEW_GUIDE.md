# Review guide: Partition universality at the optimal exponent k − k/Δ and size-Ramsey numbers of cubic graphs below n^{3/2}

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25538898](https://doi.org/10.5281/zenodo.25538898)
- **Source problem:** [arXiv:2612.15401](https://arxiv.org/abs/2612.15401)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check the proof modules.** Because `CubicSize.main_target` takes `RodlSchachtRegularity`, `RodlSchachtCounting`, `CFKOExtension` and `KRSDenseCountingExtension` as explicit hypotheses, the kernel-checked statement is the implication from these four `Prop`s to the conclusion. Using it as an unconditional size-Ramsey bound further requires the mathematical obligation of justifying that each of these exact Lean formulations is true (for example, that it follows from the cited published theorem it restates); Lean does not check this. The conclusion `SubThreeHalves` asserts the existence of a positive saving `c`; the Solution uses `c = 1/44` as its witness.

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 342 | `b893f5468f24dfb5c753e6d21f0d268a61bc7b850f66881c98adda821992348b` |
| [`comparator.json`](comparator.json) | 15 | `7bb69cc9f85125b945535cd98e483f8c941979823fa3f836ae17e93fff5e04e3` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `CubicSize.main_target`
- **Exported answer/definition(s):** `CubicSize.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Breaking the `n^{3/2}` size-Ramsey barrier for graphs of maximum degree three

Formalization of `#452 CubicSize`
(`cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction`, `PROBLEM_SPEC.md`, part (1)).

Source: N. Draganić, K. Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
arXiv:2207.05048 (J. LMS 2025). Theorem 1.1 there proves `r̂(H) ≤ n^{3/2+o(1)}` for every
`n`-vertex graph `H` with `Δ(H) ≤ 3`; the Concluding Remarks (§7) state "it is even not
completely clear that a general upper bound of `o(n^{3/2})` should hold" and that "pushing the
upper bound below `n^{3/2}` would certainly require new ideas". The target asks for a
polynomial saving, in the `t`-colour setting (`t ≥ 2`):

  for every `t ≥ 2` there is `c > 0` such that every `n`-vertex graph `H` with `Δ(H) ≤ 3`
  (`n` sufficiently large) satisfies `r̂_t(H) ≤ n^{3/2 - c}`.

As the truth value is open, the statement is posed as `if answer then P else ¬ P`.

## Notation dictionary
* Graphs are simple (`SimpleGraph`); `H` lives on `Fin n`, host graphs `G` on `Fin N`.
* "cubic" in the source means maximum degree `≤ 3`: every vertex has at most `3` neighbours.
* `e(G) = G.edgeSet.ncard` is the number of edges of `G`.
* A `t`-colouring of `E(G)` is any map `col : Sym2 (Fin N) → Fin t` (only its values on
  edges of `G` matter).
* `G → (H)_t` (`RamseyArrow`): every `t`-colouring of `E(G)` contains a monochromatic copy of
  `H`, i.e. an injective vertex map `f` sending every edge `uv` of `H` to an edge `f(u)f(v)`
  of `G` of one fixed colour `i` (a not-necessarily-induced subgraph copy).
* `r̂_t(H) ≤ m` is expressed as: there exist `N` and `G` on `Fin N` with `e(G) ≤ m` and
  `G → (H)_t`.

## Conditional spec (explicit external hypotheses)
`main_target` takes as explicit `Prop` hypotheses four cited published theorems of hypergraph
regularity theory (none is in Mathlib v4.36):
1. `RodlSchachtRegularity` — Rödl–Schacht, CPC 16 (2007) 833–885, Thm 17 (CFKO 2009 §6);
2. `RodlSchachtCounting` — Rödl–Schacht, CPC 16 (2007) 887–901, Thm 9 (CFKO 2009 §4);
3. `CFKOExtension` — Cooley–Fountoulakis–Kühn–Osthus, Combinatorica 29 (2009), §4;
4. `KRSDenseCountingExtension` — Kohayakawa–Rödl–Skokan, JCTA 97 (2002), Thm 6.5
   (dense counting and dense extension forms of CFKO 2009 §4).
The conclusion of `main_target` is unchanged.

### Hypergraph notation
* A `j`-graph on a finite vertex type `Fin N` is a `Set (Finset (Fin N))` of `j`-sets.
* `cr : Finset V → Prop` is a "crossing" predicate (a set meets each vertex class /
  cluster at most once, `Set.InjOn cls S`).
* `KClique cr j P` = `K_j(P)`: crossing `j`-sets all of whose `(j-1)`-subsets lie in `P`.
* `IsRegular cr j G P d δ r` = `G` is `(d, δ, r)`-regular w.r.t. the `(j-1)`-graph `P`:
  for every `r`-tuple `Q` of subgraphs of `P` with `|⋃ K_j(Q_i)| ≥ δ |K_j(P)|`, one has
  `|G ∩ ⋃ K_j(Q_i)| = (d ± δ) |⋃ K_j(Q_i)|`; `(d, δ)`-regular means `r = 1`.
* A `(k, top)`-complex `G : ℕ → Set (Finset V)` with classes `cls : V → Fin k`: level `i`
  (`1 ≤ i ≤ top`) consists of crossing `i`-sets, level `1` contains all singletons, and
  levels are down-closed.
* `Copies … S` = labelled partition-respecting copies of the induced subcomplex `H[S]` in
  `G` (injective class-preserving maps `S → V` sending each edge of `H` inside `S` to an
  edge of `G` of the same level); `|H|_G` is the `ncard` of `Copies … univ`.
* A family of partitions `P(k-1, a)` is encoded by labels `part j : Finset V → ℕ` for
  `1 ≤ j ≤ k-1` (`part 1 {v}` is the cluster of `v`, and for `j ≥ 2` two crossing `j`-sets
  lie in the same part of `P^(j)` iff their labels agree). The vector `a = (a_1,…,a_{k-1})`
  is `a : ℕ → ℕ` with `a j = 0` outside `1 ≤ j ≤ k-1`.
-/

namespace CubicSize

/-- Maximum degree at most `Δ`: every vertex of `H` has at most `Δ` neighbours. -/
def MaxDegLE {V : Type*} (Δ : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ v : V, (H.neighborSet v).ncard ≤ Δ

/-- Ramsey arrow `G → (H)_t`: for every `t`-colouring `col` of the edges of `G` there are a
colour `i` and an injective map `f : Fin n → Fin N` sending each edge of `H` to an edge of
`G` of colour `i`. -/
def RamseyArrow (t : ℕ) {n N : ℕ} (G : SimpleGraph (Fin N)) (H : SimpleGraph (Fin n)) :
    Prop :=
  ∀ col : Sym2 (Fin N) → Fin t, ∃ i : Fin t, ∃ f : Fin n → Fin N, Function.Injective f ∧
    ∀ u v : Fin n, H.Adj u v → G.Adj (f u) (f v) ∧ col s(f u, f v) = i

/-- The `t`-colour size-Ramsey number of `H` is at most `m`: some graph `G` with at most `m`
edges satisfies `G → (H)_t`. -/
def SizeRamseyLE (t : ℕ) {n : ℕ} (H : SimpleGraph (Fin n)) (m : ℝ) : Prop :=
  ∃ (N : ℕ) (G : SimpleGraph (Fin N)), (G.edgeSet.ncard : ℝ) ≤ m ∧ RamseyArrow t G H

/-- The polynomial-saving statement `P`: for every `t ≥ 2` there are `c > 0` and `n₀` such
that every `n`-vertex graph `H` (`n ≥ n₀`) with `Δ(H) ≤ 3` has `r̂_t(H) ≤ n^{3/2 - c}`. -/
def SubThreeHalves : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ H : SimpleGraph (Fin n), MaxDegLE 3 H →
      SizeRamseyLE t H ((n : ℝ) ^ ((3 : ℝ) / 2 - c))

/-! ### Hypergraph regularity notions (Rödl–Schacht 2007; CFKO 2009) -/

/-- Crossing predicate: `S` meets every class of `cls` at most once. -/
def Crossing {V : Type*} {ι : Type*} (cls : V → ι) (S : Finset V) : Prop :=
  Set.InjOn cls (S : Set V)

/-- `K_j(P)`: the crossing `j`-sets all of whose `(j-1)`-subsets belong to `P`. -/
def KClique {V : Type*} (cr : Finset V → Prop) (j : ℕ) (P : Set (Finset V)) :
    Set (Finset V) :=
  {S | S.card = j ∧ cr S ∧ ∀ T, T ⊆ S → T.card + 1 = j → T ∈ P}

/-- `(d, δ, r)`-regularity of a `j`-graph `G` w.r.t. a `(j-1)`-graph `P`
(Rödl–Schacht 2007): for every `r`-tuple `Q` of subgraphs of `P` with
`|⋃ᵢ K_j(Q_i)| ≥ δ |K_j(P)|`, `|G ∩ ⋃ᵢ K_j(Q_i)| = (d ± δ) |⋃ᵢ K_j(Q_i)|`. -/
def IsRegular {N : ℕ} (cr : Finset (Fin N) → Prop) (j : ℕ) (G P : Set (Finset (Fin N)))
    (d δ : ℝ) (r : ℕ) : Prop :=
  ∀ Q : Fin r → Set (Finset (Fin N)), (∀ i, Q i ⊆ P) →
    δ * ((KClique cr j P).ncard : ℝ) ≤ ((⋃ i, KClique cr j (Q i)).ncard : ℝ) →
      |((G ∩ ⋃ i, KClique cr j (Q i)).ncard : ℝ) - d * ((⋃ i, KClique cr j (Q i)).ncard : ℝ)|
        ≤ δ * ((⋃ i, KClique cr j (Q i)).ncard : ℝ)

/-! ### Families of partitions `P(k-1, a)` (Rödl–Schacht 2007, regularity lemma) -/

/-- The cluster (part of `P^(1)`) of a vertex. -/
def cluster {n : ℕ} (part : ℕ → Finset (Fin n) → ℕ) (v : Fin n) : ℕ := part 1 {v}

/-- Labels of the parts of `P^(j-1)` containing the `(j-1)`-subsets of `J`. -/
def below {n : ℕ} (part : ℕ → Finset (Fin n) → ℕ) (j : ℕ) (J : Finset (Fin n)) : Finset ℕ :=
  (J.powersetCard (j - 1)).image (part (j - 1))

/-- The `(j-1)`-polyad `P̂^(j-1)(J)` of a crossing `j`-set `J`: the union of the parts of
`P^(j-1)` containing the `(j-1)`-subsets of `J` (for `j = 2`: the union of two clusters). -/
def Polyad {n : ℕ} (part : ℕ → Finset (Fin n) → ℕ) (j : ℕ) (J : Finset (Fin n)) :
    Set (Finset (Fin n)) :=
  {T | T.card + 1 = j ∧ Crossing (cluster part) T ∧ part (j - 1) T ∈ below part j J}

/-- The part of `P^(j)` containing the crossing `j`-set `J`. -/
def PartOf {n : ℕ} (part : ℕ → Finset (Fin n) → ℕ) (j : ℕ) (J : Finset (Fin n)) :
    Set (Finset (Fin n)) :=
  {J' | J'.card = j ∧ Crossing (cluster part) J' ∧ part j J' = part j J}

/-- `part` encodes a family of partitions `P = P(k-1, a)`: `P^(1)` has clusters labelled
`< a_1`; for `2 ≤ j ≤ k-1` every part of `P^(j)` lies in `K_j` of a single `(j-1)`-polyad
and every such polyad is split into exactly `a_j` parts. -/
def IsFamilyOfPartitions {n : ℕ} (k : ℕ) (a : ℕ → ℕ) (part : ℕ → Finset (Fin n) → ℕ) :
    Prop :=
  (∀ v : Fin n, cluster part v < a 1) ∧
  ∀ j, 2 ≤ j → j + 1 ≤ k →
    (∀ J J' : Finset (Fin n), J.card = j → J'.card = j → Crossing (cluster part) J →
      Crossing (cluster part) J' → part j J = part j J' → below part j J = below part j J') ∧
    (∀ J : Finset (Fin n), J.card = j → Crossing (cluster part) J →
      (part j '' KClique (Crossing (cluster part)) j (Polyad part j J)).ncard = a j)

/-- `P` is `(η, δ, a)`-equitable: all `a_1` clusters have size `n / a_1`; all but at most
`η·C(n,k)` `k`-subsets are crossing; and for `2 ≤ j ≤ k-1` every part of `P^(j)` is
`(1/a_j, δ)`-regular w.r.t. its underlying `(j-1)`-polyad. -/
def IsEquitable {n : ℕ} (k : ℕ) (η δ : ℝ) (a : ℕ → ℕ) (part : ℕ → Finset (Fin n) → ℕ) :
    Prop :=
  (∀ i, i < a 1 → a 1 * {v : Fin n | cluster part v = i}.ncard = n) ∧
  (({S : Finset (Fin n) | S.card = k ∧ ¬ Crossing (cluster part) S}.ncard : ℝ)
      ≤ η * (n.choose k : ℝ)) ∧
  ∀ j, 2 ≤ j → j + 1 ≤ k → ∀ J : Finset (Fin n), J.card = j → Crossing (cluster part) J →
    IsRegular (Crossing (cluster part)) j (PartOf part j J) (Polyad part j J)
      (1 / (a j : ℝ)) δ 1

/-- The `k`-graph `X` is `(δ_k, r)`-regular w.r.t. `P`: all but at most `δ_k n^k` crossing
`k`-sets `K` lie in a polyad `P̂^(k-1)(K)` w.r.t. which `X` is `(d, δ_k, r)`-regular for
some `d ≥ 0`. -/
def IsRegularWrt {n : ℕ} (k : ℕ) (X : Set (Finset (Fin n))) (δk : ℝ) (r : ℕ)
    (part : ℕ → Finset (Fin n) → ℕ) : Prop :=
  ({K : Finset (Fin n) | K.card = k ∧ Crossing (cluster part) K ∧
      ¬ ∃ d : ℝ, 0 ≤ d ∧ IsRegular (Crossing (cluster part)) k X (Polyad part k K) d δk r}.ncard
    : ℝ) ≤ δk * (n : ℝ) ^ k

/-- **External theorem 1** (Rödl–Schacht strong hypergraph regularity lemma; V. Rödl,
M. Schacht, *Regular partitions of hypergraphs: Regularity lemmas*, CPC 16 (2007) 833–885,
Theorem 17; restated in Cooley–Fountoulakis–Kühn–Osthus, Combinatorica 29 (2009), §6).
For all `k ≥ 2`, `η, δ_k > 0`, `r : ℕ^{k-1} → ℕ_{≥1}`, `δ : ℕ^{k-1} → (0,1]` there are
`T₀, n₀` such that every `k`-graph `X` on `n ≥ n₀` vertices with `T₀! ∣ n` admits an
`(η, δ(a), a)`-equitable family of partitions `P(k-1, a)`, `a ∈ [T₀]^{k-1}`, w.r.t. which
`X` is `(δ_k, r(a))`-regular. -/
def RodlSchachtRegularity : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ η δk : ℝ, 0 < η → 0 < δk →
  ∀ (r : (ℕ → ℕ) → ℕ) (δ : (ℕ → ℕ) → ℝ), (∀ a, 1 ≤ r a) → (∀ a, 0 < δ a ∧ δ a ≤ 1) →
  ∃ T₀ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → T₀.factorial ∣ n →
  ∀ X : Set (Finset (Fin n)), (∀ S ∈ X, S.card = k) →
  ∃ a : ℕ → ℕ, (∀ j, (1 ≤ j ∧ j + 1 ≤ k → 1 ≤ a j ∧ a j ≤ T₀) ∧
      (¬ (1 ≤ j ∧ j + 1 ≤ k) → a j = 0)) ∧
  ∃ part : ℕ → Finset (Fin n) → ℕ, IsFamilyOfPartitions k a part ∧
    IsEquitable k η (δ a) a part ∧ IsRegularWrt k X δk (r a) part

/-! ### Complexes, regular complexes and partition-respecting copies (CFKO 2009, §4) -/

/-- `G` is a `(k, top)`-complex with vertex classes `cls`: for `1 ≤ i ≤ top`, level `i`
consists of crossing `i`-sets; level `1` contains every singleton; and every `(i-1)`-subset
of an `i`-edge (`2 ≤ i ≤ top`) is an `(i-1)`-edge. -/
def IsComplex {V : Type*} {k : ℕ} (cls : V → Fin k) (top : ℕ) (G : ℕ → Set (Finset V)) :
    Prop :=
  (∀ i, 1 ≤ i → i ≤ top → ∀ S ∈ G i, S.card = i ∧ Crossing cls S) ∧
  (∀ v : V, ({v} : Finset V) ∈ G 1) ∧
  (∀ i, 2 ≤ i → i ≤ top → ∀ S ∈ G i, ∀ T, T ⊆ S → T.card + 1 = i → T ∈ G (i - 1))

/-- Every vertex class of `cls` has exactly `n` vertices. -/
def ClassesOfSize {N k : ℕ} (cls : Fin N → Fin k) (n : ℕ) : Prop :=
  ∀ c : Fin k, {v : Fin N | cls v = c}.ncard = n

/-- `G_j` restricted to the `j`-set `A` of classes. -/
def LevelOn {N k : ℕ} (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))) (j : ℕ)
    (A : Finset (Fin k)) : Set (Finset (Fin N)) :=
  {S | S ∈ G j ∧ S.image cls = A}

/-- `G_{j}` restricted to sets whose classes lie in `A`. -/
def LevelWithin {N k : ℕ} (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))) (j : ℕ)
    (A : Finset (Fin k)) : Set (Finset (Fin N)) :=
  {S | S ∈ G j ∧ S.image cls ⊆ A}

/-- Lower levels are regular: for `2 ≤ j ≤ k-1` and every `j`-set `A` of classes, `G_j[A]`
is `(d_j, δ)`-regular w.r.t. `G_{j-1}[A]` (for `j = 2`: `G_2[V_a, V_b]` is
`(d_2, δ)`-regular). -/
def LowerRegular {N k : ℕ} (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N)))
    (d : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ j, 2 ≤ j → j + 1 ≤ k → ∀ A : Finset (Fin k), A.card = j →
    IsRegular (Crossing cls) j (LevelOn cls G j A) (LevelWithin cls G (j - 1) A) (d j) δ 1

/-- `G` is a `(d, δ_k, δ, r)`-regular `(k,k)`-complex: lower levels `(d_j, δ)`-regular and
`G_k` `(d_k, δ_k, r)`-regular w.r.t. `G_{k-1}`. -/
def IsRegularComplex {N k : ℕ} (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N)))
    (d : ℕ → ℝ) (δk δ : ℝ) (r : ℕ) : Prop :=
  IsComplex cls k G ∧ LowerRegular cls G d δ ∧
    IsRegular (Crossing cls) k (G k) (G (k - 1)) (d k) δk r

/-- Image of `e ⊆ S` under a map defined on `S`. -/
noncomputable def imageOn {N m : ℕ} (S : Finset (Fin m)) (f : {x // x ∈ S} → Fin N)
    (e : Finset (Fin m)) : Finset (Fin N) := by
  classical
  exact (Finset.univ.filter (fun x : {x // x ∈ S} => x.1 ∈ e)).image f

/-- Labelled partition-respecting copies of the induced subcomplex `H[S]` of the
`(k, top)`-complex `H` in `G`: injective maps `f : S → V` with `f(X_i ∩ S) ⊆ V_i` sending
every `i`-edge of `H` inside `S` (`2 ≤ i ≤ top`) to an `i`-edge of `G`. -/
def Copies {N m k : ℕ} (top : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N)))
    (clsW : Fin m → Fin k) (H : ℕ → Set (Finset (Fin m))) (S : Finset (Fin m)) :
    Set ({x // x ∈ S} → Fin N) :=
  {f | Function.Injective f ∧ (∀ x, cls (f x) = clsW x.1) ∧
    ∀ i, 2 ≤ i → i ≤ top → ∀ e ∈ H i, e ⊆ S → imageOn S f e ∈ G i}

/-- Copies of `H` in `G` extending a given copy `f₀` of `H[S]`. -/
def Extensions {N m k : ℕ} (top : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N)))
    (clsW : Fin m → Fin k) (H : ℕ → Set (Finset (Fin m))) (S : Finset (Fin m))
    (f₀ : {x // x ∈ S} → Fin N) : Set ({x // x ∈ (Finset.univ : Finset (Fin m))} → Fin N) :=
  {f | f ∈ Copies top cls G clsW H Finset.univ ∧
    ∀ x : {x // x ∈ S}, f ⟨x.1, Finset.mem_univ _⟩ = f₀ x}

/-- `e_i(H[S])`: the number of `i`-edges of `H` inside `S`. -/
noncomputable def edgesIn {m : ℕ} (H : ℕ → Set (Finset (Fin m))) (i : ℕ) (S : Finset (Fin m)) : ℕ :=
  {e | e ∈ H i ∧ e ⊆ S}.ncard

/-- **External theorem 2** (Rödl–Schacht counting lemma for regular complexes; V. Rödl,
M. Schacht, *Regular partitions of hypergraphs: Counting lemmas*, CPC 16 (2007) 887–901,
Theorem 9; general-subcomplex form of CFKO 2009 §4). For `k ≥ 2`, `ℓ ≥ 1`, `β, d_k > 0`
there is `δ_k > 0` such that for all `d_2, …, d_{k-1} > 0` there are `δ > 0`, `r, n₀` such
that for every `(d, δ_k, δ, r)`-regular `(k,k)`-complex `G` with classes of size `n ≥ n₀`
and every `(k,k)`-complex `H` on at most `ℓ` vertices,
`|H|_G = (1 ± β) n^{|H|} ∏_{i=2}^k d_i^{e_i(H)}`. -/
def RodlSchachtCounting : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ β dk : ℝ, 0 < β → 0 < dk →
  ∃ δk : ℝ, 0 < δk ∧ ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ k → 0 < d i) → d k = dk →
  ∃ δ : ℝ, 0 < δ ∧ ∃ r n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ (N : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))), ClassesOfSize cls n →
    IsRegularComplex cls G d δk δ r →
  ∀ (m : ℕ) (clsW : Fin m → Fin k) (H : ℕ → Set (Finset (Fin m))), m ≤ ℓ →
    IsComplex clsW k H →
    |((Copies k cls G clsW H Finset.univ).ncard : ℝ) -
        (n : ℝ) ^ m * ∏ i ∈ Finset.Icc 2 k, d i ^ (H i).ncard|
      ≤ β * ((n : ℝ) ^ m * ∏ i ∈ Finset.Icc 2 k, d i ^ (H i).ncard)

/-- **External theorem 3** (Cooley–Fountoulakis–Kühn–Osthus extension lemma; O. Cooley,
N. Fountoulakis, D. Kühn, D. Osthus, *Embeddings and Ramsey numbers of sparse k-uniform
hypergraphs*, Combinatorica 29 (2009) 263–297, §4). For `k ≥ 2`, `ℓ > ℓ' ≥ 1`, `β, d_k > 0`
there is `δ_k > 0` such that for all `d_2, …, d_{k-1} > 0` there are `δ > 0`, `r, n₀` such
that for every `(d, δ_k, δ, r)`-regular `(k,k)`-complex `G` with classes of size `n ≥ n₀`,
every `(k,k)`-complex `H` on `ℓ` vertices and every induced subcomplex `H' = H[S]` on `ℓ'`
vertices, all but at most `β |H'|_G` copies `H'_0` of `H'` satisfy
`|H'_0 → H|_G = (1 ± β) n^{ℓ-ℓ'} ∏_{i=2}^k d_i^{e_i(H) - e_i(H')}`. -/
def CFKOExtension : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ℓ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → ∀ β dk : ℝ, 0 < β → 0 < dk →
  ∃ δk : ℝ, 0 < δk ∧ ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ k → 0 < d i) → d k = dk →
  ∃ δ : ℝ, 0 < δ ∧ ∃ r n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ (N : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))), ClassesOfSize cls n →
    IsRegularComplex cls G d δk δ r →
  ∀ (clsW : Fin ℓ → Fin k) (H : ℕ → Set (Finset (Fin ℓ))), IsComplex clsW k H →
  ∀ S : Finset (Fin ℓ), S.card = ℓ' →
    ({f₀ | f₀ ∈ Copies k cls G clsW H S ∧
        ¬ |((Extensions k cls G clsW H S f₀).ncard : ℝ) -
            (n : ℝ) ^ (ℓ - ℓ') * ∏ i ∈ Finset.Icc 2 k,
              d i ^ ((H i).ncard - edgesIn H i S)|
          ≤ β * ((n : ℝ) ^ (ℓ - ℓ') * ∏ i ∈ Finset.Icc 2 k,
              d i ^ ((H i).ncard - edgesIn H i S))}.ncard : ℝ)
      ≤ β * ((Copies k cls G clsW H S).ncard : ℝ)

/-- **External theorem 4** (Kohayakawa–Rödl–Skokan dense counting and dense extension
lemmas; Y. Kohayakawa, V. Rödl, J. Skokan, *Hypergraphs, quasi-randomness, and conditions
for regularity*, JCTA 97 (2002) 307–352, Theorem 6.5; extension form as in CFKO 2009 §4).
For `k ≥ 3`, `ℓ ≥ 1`, `β, d_2, …, d_{k-1} > 0` there are `δ > 0`, `n₀` such that for every
`(k,k-1)`-complex `G` with classes of size `n ≥ n₀` whose levels `2 ≤ j ≤ k-1` are
`(d_j, δ)`-regular: (i) every `(k,k-1)`-complex `H` on at most `ℓ` vertices has
`|H|_G = (1 ± β) n^{|H|} ∏_{i=2}^{k-1} d_i^{e_i(H)}`; (ii) for every induced subcomplex
`H' = H[S]` with `1 ≤ |H'| < |H|`, all but at most `β |H'|_G` copies `H'_0` of `H'` satisfy
`|H'_0 → H|_G = (1 ± β) n^{|H|-|H'|} ∏_{i=2}^{k-1} d_i^{e_i(H) - e_i(H')}`. -/
def KRSDenseCountingExtension : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ β : ℝ, 0 < β →
  ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ k → 0 < d i) →
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ (N : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))), ClassesOfSize cls n →
    IsComplex cls (k - 1) G → LowerRegular cls G d δ →
  ∀ (m : ℕ) (clsW : Fin m → Fin k) (H : ℕ → Set (Finset (Fin m))), m ≤ ℓ →
    IsComplex clsW (k - 1) H →
    (|((Copies (k - 1) cls G clsW H Finset.univ).ncard : ℝ) -
        (n : ℝ) ^ m * ∏ i ∈ Finset.Icc 2 (k - 1), d i ^ (H i).ncard|
      ≤ β * ((n : ℝ) ^ m * ∏ i ∈ Finset.Icc 2 (k - 1), d i ^ (H i).ncard)) ∧
    ∀ S : Finset (Fin m), 1 ≤ S.card → S.card < m →
      ({f₀ | f₀ ∈ Copies (k - 1) cls G clsW H S ∧
          ¬ |((Extensions (k - 1) cls G clsW H S f₀).ncard : ℝ) -
              (n : ℝ) ^ (m - S.card) * ∏ i ∈ Finset.Icc 2 (k - 1),
                d i ^ ((H i).ncard - edgesIn H i S)|
            ≤ β * ((n : ℝ) ^ (m - S.card) * ∏ i ∈ Finset.Icc 2 (k - 1),
                d i ^ ((H i).ncard - edgesIn H i S))}.ncard : ℝ)
        ≤ β * ((Copies (k - 1) cls G clsW H S).ncard : ℝ)

/-- The (open) truth value of `SubThreeHalves`. -/
def answer : Bool := sorry

/-- **Main target** (arXiv:2207.05048, Concluding Remarks; `#452 CubicSize` part (1)),
conditional on the four cited published hypergraph-regularity theorems above (Rödl–Schacht
regularity lemma, Rödl–Schacht counting lemma, CFKO extension lemma, Kohayakawa–Rödl–Skokan
dense counting/extension lemmas): decide whether the `t`-colour size-Ramsey number of every
`n`-vertex graph of maximum degree `3` is at most `n^{3/2 - c}` for some `c = c(t) > 0` and
all large `n`. -/
theorem main_target (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) :
    if answer then SubThreeHalves else ¬ SubThreeHalves := by
  sorry

end CubicSize
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** CubicSize.main_target proves, conditional on four cited theorems stated as explicit Prop hypotheses (RodlSchachtRegularity, RodlSchachtCounting, CFKOExtension, KRSDenseCountingExtension), the statement `if answer then SubThreeHalves else ¬ SubThreeHalves` with answer = true. SubThreeHalves, fixed in Challenge.lean, says: for every t ≥ 2 there exist a saving c > 0 and n₀ such that every n-vertex graph H with Δ(H) ≤ 3 and n ≥ n₀ satisfies r̂_t(H) ≤ n^{3/2−c}, i.e. some graph G, which may depend on H, has at most n^{3/2−c} edges and G → (H)_t. The Challenge quantifies existentially over the saving c; the Solution uses c = 1/44 as its witness, which is the bound r̂_t(H) ≤ n^{3/2−1/44} of Corollary 1.2(a) of the manuscript. The proof follows the manuscript at (k, Δ, s, θ) = (2, 3, 6, 11/6), r₀ = 16: the lift (Lemma 2.1), the imported container theorem (Theorem 3.1 = [Le2026Hypergraph, Theorem 1.1], with its supporting Proposition 2.1, Theorem 2.2 and Lemma 3.1 there, including the Campos–Cheng container lemma, all proved in Lean), and the clique-percolation argument (Section 4, proof of Theorem 1.3) give for each H a host with at most K_t n^{16/11}(log n)^2 edges, and 16/11 < 65/44. The manuscript's Theorem 1.3 for general (k, Δ, s, θ), Theorem 1.1 (optimal partition-universality exponent k − k/Δ), the cubic exponent 4/3 of Corollary 1.2(a), Corollary 1.2(b), Remark 5.1, Proposition 5.2 and Proposition 6.1 are not formalized.
- **Mechanization boundary:** Lean-verified (standard axioms only) for the conditional cubic statement SubThreeHalves (Solution witness c = 1/44, the bound r̂_t(H) ≤ n^{3/2−1/44} of Corollary 1.2(a)), conditional on four cited theorems taken as explicit hypotheses: the Rödl–Schacht strong hypergraph regularity lemma (Combin. Probab. Comput. 2007, Theorem 17), the Rödl–Schacht counting lemma (Combin. Probab. Comput. 2007), the Cooley–Fountoulakis–Kühn–Osthus extension lemma (Combinatorica 2009, Section 4), and the Kohayakawa–Rödl–Skokan dense counting and extension lemmas (J. Combin. Theory Ser. A 2002). Lean's kernel checks the implication from these four hypotheses to the conclusion. Using the result as an unconditional size-Ramsey bound additionally requires the mathematical (not kernel-checked) obligation of justifying that the exact Lean formulations RodlSchachtRegularity, RodlSchachtCounting, CFKOExtension and KRSDenseCountingExtension in Challenge.lean are true, for example by checking that each follows from the cited published theorem. The Campos–Cheng container lemma, Ramsey's theorem, Hoeffding bounds, the lift, supersaturation, containers and the percolation union bound are proved in Lean for this case. The manuscript's general theorem for all (k, Δ, s, θ), the optimal exponent k − k/Δ, the cubic exponent 4/3, the counting lower bound (cited from Alon–Capalbo–Kohayakawa–Rödl–Ruciński–Szemerédi and Nenadov), the non-regular density comparison and the fixed-clique-size obstruction (which also uses biregular graphs of large girth, Füredi–Lazebnik–Seress–Ustimenko–Woldar 1995) are proved in prose only.
- **Statement divergences from source paper:** The Challenge statement SubThreeHalves quantifies existentially over the saving: it asserts that some c > 0 works for each t ≥ 2, whereas Corollary 1.2(a) of the manuscript states the explicit exponents 4/3 + o(1) and 3/2 − 1/44; the Solution proves the existential statement with witness c = 1/44. The Lean statement is specialized to graphs (k = 2), Δ = 3, s = 6, θ = 11/6 and proves the size-Ramsey arrow G → (H)_t for each fixed H, with a host G that may depend on H, rather than (n, 3, t)-partition universality for the whole family, so the union over all subcubic H and the maximum-degree bound of Theorem 1.3(b) are not formalized. The Lean lift uses a cubic-specific minimal-block-count partition instead of the general connected-block merging, and the container fingerprint bound uses (log N)^2 in place of L(N, H). The four external regularity, counting and extension lemmas are explicit Prop hypotheses of CubicSize.main_target, not proved.

## 3. Proof architecture and module map

Section 2 lifts a k-graph H with bounded degree and connected tail density at most θ to an r_0-partite r_0-graph H^(r_0): it repeatedly merges a minimum-cardinality family of blocks whose union has θ-excess (|E| − 1) − θ(|V| − k) larger than the sum of the blocks' own excesses (keeping blocks connected and of order at most s), then pads each block with fresh dummy vertices, so that m_(r_0)(H^(r_0)) ≤ θ^(r_0) := ((r_0 − k) + 1/θ)^{-1}; the container exponent r_0 − 1/θ^(r_0) equals k − 1/θ. Section 3 imports the container theorem of the companion note [Le2026Hypergraph, Theorem 1.1] for the single-edge pattern K_r^(r) (proved there from an avoiding supersaturation theorem via Rödl–Schacht regularity and the CFKO lemmas, Proposition 2.1 and Theorem 2.2, a cover-weight lemma, Lemma 3.1, and the Campos–Cheng container lemma) and checks its hypotheses for H^(r_0). Section 4 takes the host to be the k-shadow of a random family of q-sets, q = R_t^(k)(r_0); it proves the new edge and maximum-degree bounds and the lower bounds on μ valid for all k ≥ 2, and then runs the Ramsey-colouring, container and fingerprint union-bound argument of [Le2026Hypergraph, Theorem 1.5(a)] verbatim with Lemma 2.1 substituted. Section 5 bounds the tail density by Δ/k + (Δ − 1)/(s + 1 − k), deduces the optimal exponent k − k/Δ and the explicit cubic bounds n^{16/11} and n^{10/7} up to (log n)^2, proves the strict gap θ_nr(k, Δ) > Δ/k, and cites the counting lower bound; Section 6 shows that a fixed clique size misses the optimal exponent, using high-girth regular hypergraphs and a first-moment bound.

Total Lean source: **57 modules** (**15,045 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BinomialWeight.lean`](BinomialWeight.lean) | 193 | BinomialWeight: the binomial random subset as a finite weighted sum (Lemma 5.1(3)) — `bw` (L25), `bw_nonneg` (L27), `sum_bw` (L32), `sum_bw_interval` (L38), `sum_bw_card` (L93), `binom_tail_sum` (L118) |
| [`CamposCheng.lean`](CamposCheng.lean) | 114 | CamposCheng: the cover hypergraph container lemma (finite `Finset` form) — `camposCheng` (L40) |
| [`CaseCCount.lean`](CaseCCount.lean) | 100 | CaseCCount: dense counting and dense extension on induced subcomplexes — `isComplex_mono_top` (L26), `denseCount_induced` (L32), `denseExt_induced` (L66) |
| [`CaseCDefs.lean`](CaseCDefs.lean) | 76 | CaseCDefs: fibres and useful pairs for the 3-shell argument of Case (c) — `fiberN` (L27), `fiberStar` (L34), `pairTarget` (L43), `IsUseful` (L51), `badPartners` (L61), `goodN` (L68) |
| [`CaseCFiberA.lean`](CaseCFiberA.lean) | 252 | CaseCFiberA: the crude fibre bound and the 3-shell decomposition of a fibre — `fiberN_le_minus` (L149), `fiberN_le_sum` (L219) |
| [`CaseCFiberB.lean`](CaseCFiberB.lean) | 509 | CaseCFiberB: the fibre bound for copies in `𝒰` — `fiberN_le_good` (L339) |
| [`CaseCFiberLower.lean`](CaseCFiberLower.lean) | 132 | CaseCFiberLower: typical maps have many extensions (Case (c) of Proposition 3.1) — `caseC_fiber_lower` (L66), `caseC_typical_sum` (L123) |
| [`CaseCMass.lean`](CaseCMass.lean) | 256 | CaseCMass: the atypical mass estimate of Case (c) — `atyp_le` (L38), `caseC_atypical_mass` (L126) |
| [`CaseCPairs.lean`](CaseCPairs.lean) | 293 | CaseCPairs: gluing, level-`top` extensions and elementary map counts — `ExtToL` (L55), `extTo_eq_extToL` (L60), `copies_mono_top` (L66), `extToL_mono_top` (L72), `resSub_mem_copies` (L80), `glueOn` (L96), +9 more |
| [`CaseCShell.lean`](CaseCShell.lean) | 362 | CaseCShell: distance shells around `h` in the 2-section of `(∂H)[U]` — `distBall` (L31), `layer` (L39), `pairSet` (L45), `fSet` (L50), `distBall_mono` (L74), `self_mem_distBall` (L80), +17 more |
| [`CaseCShellEdges.lean`](CaseCShellEdges.lean) | 357 | CaseCShellEdges: edge-count identities for the shells of Case (c) — `faces_through_le` (L121), `edgesIn_le_card_mul` (L145), `edgesIn_ball_sub` (L165), `edgesIn_pairSet` (L193), `edgesIn_star_sub` (L219), `edgesIn_top_fSet_le` (L256), +5 more |
| [`CaseCUseful.lean`](CaseCUseful.lean) | 460 | CaseCUseful: few non-useful pairs and Markov's inequality — `nonuseful_pairs_le` (L246), `not_goodN_le` (L423) |
| [`Challenge.lean`](Challenge.lean) | 342 | Breaking the `n^{3/2}` size-Ramsey barrier for graphs of maximum degree three — `MaxDegLE` (L76), `RamseyArrow` (L82), `SizeRamseyLE` (L89), `SubThreeHalves` (L94), `Crossing` (L102), `KClique` (L106), +24 more |
| [`CoverWeight.lean`](CoverWeight.lean) | 451 | CoverWeight: divisibility-free cover-weight supersaturation (Lemma 4.1) — `coverWeight_supersat` (L370) |
| [`Embed.lean`](Embed.lean) | 454 | Embed: the `𝒴`-avoiding complex embedding (Proposition 3.1) — `Basic31.` (L40), `stepFactor_nonneg` (L52), `sigma_ge_Eall_sub_Ebad` (L61), `sigma_step` (L79), `step31_all` (L108), `sigma_ge_pow` (L124), +2 more |
| [`EmbedBad.lean`](EmbedBad.lean) | 89 | EmbedBad: Step (d) of Proposition 3.1 (bad `𝒴`-extensions via 2-section BFS) — `stepD_Ebad_upper` (L28) |
| [`EmbedBadAux.lean`](EmbedBadAux.lean) | 850 | EmbedBadAux: counting, telescoping and summation lemmas for Step (d) of Proposition 3.1 — `alpha_le_one` (L27), `ebad_witness` (L64), `ebad_count` (L610), `sigma_telescopeD` (L625), `sum_sq_half_pow` (L671), `eps_D_pow_le` (L681), +3 more |
| [`EmbedCaseA.lean`](EmbedCaseA.lean) | 278 | EmbedCaseA: Case (a) of Proposition 3.1 — `caseA_step` (L216) |
| [`EmbedCaseB.lean`](EmbedCaseB.lean) | 513 | EmbedCaseB: shared set-up of Proposition 3.1 and Case (b) — `resErase` (L38), `resSub` (L43), `Eall` (L49), `Ebad` (L55), `adj2` (L63), `compOf` (L67), +31 more |
| [`EmbedCaseBAux.lean`](EmbedCaseBAux.lean) | 350 | EmbedCaseBAux: structural lemmas for Case (b) of Proposition 3.1 — `bdry_pair` (L31), `bdry_nonempty` (L43), `edgesIn_monoB` (L51), `edgesIn_sub` (L57), `mem_compOf` (L71), `compOf_subset` (L76), +13 more |
| [`EmbedCaseBProof.lean`](EmbedCaseBProof.lean) | 244 | EmbedCaseBProof: Case (b) of Proposition 3.1 — `caseB_Eall_lower` (L28) |
| [`EmbedCaseC.lean`](EmbedCaseC.lean) | 137 | EmbedCaseC: Case (c) of Proposition 3.1 (hereditary 3-shell induction) — `epsR` (L28), `epsR1` (L32), `s0C` (L38), `caseC_Eall_lower` (L67) |
| [`EmbedCaseCAux.lean`](EmbedCaseCAux.lean) | 253 | EmbedCaseCAux: shells, telescoping and the two counting estimates of Case (c) — `nbrSet` (L32), `ballSet` (L38), `nbrSet_subset_erase` (L42), `nbrSet_subset_ball` (L48), `h_not_mem_nbrSet` (L52), `ballSet_subset` (L56), +10 more |
| [`EmbedDefs.lean`](EmbedDefs.lean) | 240 | EmbedDefs: the complex `∂H`, partial `𝒴`-avoiding embeddings `Φ_𝒴(U)` and `σ(U)` — `bdry` (L34), `edgesInside` (L38), `Phi` (L43), `sigma` (L50), `stepFactor` (L56), `mem_imageOn` (L64), +8 more |
| [`Exponent.lean`](Exponent.lean) | 55 | Exponent: `K n^{16/11} (log n)^2 ≤ n^{3/2 - 1/44}` eventually — `exponent_bound` (L17) |
| [`HCContainerBasic.lean`](HCContainerBasic.lean) | 161 | Fingerprints and containers — `FingerprintCollection` (L43), `ContainerFingerprintFamily` (L57), `sandwich` (L68), `exists_containerFingerprintFamily_iff` (L77), `exists_fingerprints_image` (L101), `exists_fingerprints_containers_cover_of_comap` (L134) |
| [`HCConvex.lean`](HCConvex.lean) | 44 | Comparing logarithms of `1 - p` and `1 - δ` — `mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub` (L28) |
| [`HCCover.lean`](HCCover.lean) | 388 | The cover hypergraph container lemma with logarithmic dependence on the uniformity — `exists_containers_cover` (L73), `setBernoulli_real_indepSets_le_exp` (L310), `exists_fingerprints_containers_cover` (L332), `finsum_prob_indep_le_exp` (L348) |
| [`HCFragment.lean`](HCFragment.lean) | 88 | Minimal fragments — `minimalFragments` (L47), `exists_mem_sdiff_eq_of_mem_minimalFragments` (L50), `disjoint_of_mem_minimalFragments` (L54), `subset_of_mem_minimalFragments` (L59), `exists_mem_minimalFragments_subset` (L65), `sep_eq_of_subset_sdiff_mem_minimalFragments` (L74) |
| [`HCHypergraphBasic.lean`](HCHypergraphBasic.lean) | 197 | Independent sets, covers and minimal edges of hypergraphs — `finite_edgeSet` (L52), `IsIndep` (L59), `indepSets` (L63), `mem_indepSets` (L67), `IsIndep.subset_vertexSet` (L69), `IsIndep.not_subset` (L72), +19 more |
| [`HCImage.lean`](HCImage.lean) | 125 | Images of hypergraphs under injective maps — `comap` (L43), `image_comap_val` (L49), `ncard_vertexSet_comap_val` (L61), `isIndep_image_iff` (L67), `indepSets_image` (L73), `Covers.image` (L84), +3 more |
| [`HCInterpolatingAlgorithm.lean`](HCInterpolatingAlgorithm.lean) | 518 | The interpolating container algorithm of Campos and Samotij — `insertEdge` (L58), `sdiff_covers` (L67), `insertEdge_covers` (L71), `IsIndep.subset_diff_setOf_singleton_mem` (L75), `indepSets_induce_of_subset` (L81), `one_sub_pow_le_setBernoulli_real_indepSets` (L89), +30 more |
| [`HCRandomSet.lean`](HCRandomSet.lean) | 131 | The probability that a random set is independent — `Covers.setBernoulli_real_indepSets_le` (L52), `setBernoulli_real_sep_indepSets_eq_pow_mul` (L62), `setBernoulli_real_indepSets_le_one_sub_pow` (L71), `finsum_mem_indepSets_ncard_mul_setBernoulli_real_le` (L80), `setBernoulli_real_indepSets_pos` (L87), `mul_log_one_sub_le_log_setBernoulli_real_indepSets` (L120) |
| [`HCSetBernoulli.lean`](HCSetBernoulli.lean) | 204 | Basic properties of random sets — `setBernoulli_real_setOf_mem` (L47), `subset_of_setBernoulli_real_singleton_ne_zero` (L66), `setBernoulli_real_congr` (L74), `setBernoulli_real_mono` (L84), `setBernoulli_real_compl` (L97), `setBernoulli_real_inter_add_sdiff` (L105), +6 more |
| [`HCSetBernoulliEntropy.lean`](HCSetBernoulliEntropy.lean) | 169 | The density of a decreasing family bounds its probability from below — `mul_log_one_sub_le_mul_log_setBernoulli_real` (L150) |
| [`HCSetBernoulliHarris.lean`](HCSetBernoulliHarris.lean) | 130 | Harris' inequality for random sets — `setBernoulli_real_inter_le_mul` (L83), `finsum_mem_ncard_mul_setBernoulli_real_le` (L121) |
| [`HCSprinkleCover.lean`](HCSprinkleCover.lean) | 207 | The cover container lemma with logarithmic dependence on the uniformity — `roundCount` (L54), `one_le_roundCount` (L57), `log_succ_le_two_mul_log` (L59), `roundCount_le_mul_log` (L65), `exists_fingerprints_containers_cover_of_mul_le` (L118), `exists_fingerprints_containers_cover` (L174) |
| [`HCSprinkleIterate.lean`](HCSprinkleIterate.lean) | 141 | Iterating the rounds — `refinedFragments_covers` (L38), `exists_cover_of_iterate` (L76) |
| [`HCSprinkleRound.lean`](HCSprinkleRound.lean) | 278 | One round of sprinkling — `IsIndep.empty_notMem_edgeSet_sdiff` (L39), `mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff` (L43), `sum_coeff_le` (L58), `exists_round` (L235) |
| [`HCSprinkleRounds.lean`](HCSprinkleRounds.lean) | 97 | How many rounds are needed — `nextk` (L32), `nextk_lt` (L34), `sub_nextk` (L38), `nextk_sub_one_le` (L43), `iterate_nextk_sub_one_le` (L59), `one_sub_one_div_pow_le` (L69), +1 more |
| [`HCSprinkleSingletonEdges.lean`](HCSprinkleSingletonEdges.lean) | 91 | Singleton edges under the hardcore condition — `ncard_setOf_singleton_mem_sdiff_le` (L68) |
| [`HCSprinkleSwitch.lean`](HCSprinkleSwitch.lean) | 336 | The switching estimate — `refinedFragments` (L59), `ncard_setOf_subset_ncard_le_le` (L79), `switching` (L283) |
| [`HCWeight.lean`](HCWeight.lean) | 79 | The weight of a hypergraph and its uniform parts — `weight` (L43), `weight_bot` (L47), `weight_sup_le` (L51), `slice` (L61), `mem_edgeSet_slice` (L64), `sum_weight_slice` (L68) |
| [`Lift.lean`](Lift.lean) | 632 | Lift: the dense-block merging lift `H ↦ H^(16)` (Lemma 2.1, cubic case) — `lift_dense_small` (L79), `lift` (L621) |
| [`MultiScale.lean`](MultiScale.lean) | 293 | MultiScale: `r`-partite `r`-graph containers with a direct edge-count bound (Theorem 4.2) — `RSet` (L27), `toEdges` (L30), `ofEdges` (L34), `multiScale` (L125) |
| [`PercCount.lean`](PercCount.lean) | 74 | PercCount: generic counting and union-bound lemmas for the percolation host (Section 5.2) — `card_superset_le` (L20), `sum_biUnion_le_of_nonneg` (L41), `sum_powerset_card_le` (L58) |
| [`PercParams.lean`](PercParams.lean) | 240 | PercParams: asymptotic choice of `N` and `p` (Section 5.2) — `params_exist` (L190) |
| [`Percolation.lean`](Percolation.lean) | 486 | Percolation: binomial `q`-clique percolation hosts (Theorem 1.1 / Section 5.2, cubic case) — `host` (L45), `host_edges_card` (L67), `mono_free` (L94), `qbad` (L115), `qbad_card` (L123), `bad_sandwich` (L187), +4 more |
| [`Prelims.lean`](Prelims.lean) | 107 | Prelims: uniform hypergraphs, embeddings, densities and `𝒴`-avoidance — `IsUnif` (L38), `IsEmb` (L42), `HDegLE` (L46), `DensLE` (L51), `IsPartite` (L56), `edgeImg` (L60), +8 more |
| [`Ramsey.lean`](Ramsey.lean) | 104 | Ramsey: the multicolour graph Ramsey number `R_t(r)` exists — `ramsey_exists` (L80) |
| [`RegComplex.lean`](RegComplex.lean) | 508 | RegComplex: the regular complex on the clusters of `e₀` (Theorem 3.2, Step 2c) — `build_complex` (L490) |
| [`RegPolyad.lean`](RegPolyad.lean) | 448 | RegPolyad: prefix restriction and the cleaning count (Theorem 3.2, Steps 2a–2b) — `restrict_prefix` (L51), `exists_dense_regular_polyad` (L303) |
| [`Regularize.lean`](Regularize.lean) | 498 | Regularize: regularity cleaning and extraction of a regular complex (Theorem 3.2, Step 2) — `regDvec` (L155), `regularize` (L330) |
| [`Slice.lean`](Slice.lean) | 261 | Slice: Hoeffding slicing of a regular top level to an exact density (Theorem 3.2, Step 2) — `sliceWt` (L63), `slice` (L167) |
| [`Solution.lean`](Solution.lean) | 45 | Solution: `r̂_t(H) ≤ n^{3/2 - 1/44}` for every subcubic `H` (conditional on four cited theorems) — `answer` (L28), `main_target` (L34) |
| [`Spec.lean`](Spec.lean) | 334 | Spec: the challenge definitions (verbatim) — `MaxDegLE` (L82), `RamseyArrow` (L88), `SizeRamseyLE` (L95), `SubThreeHalves` (L100), `Crossing` (L108), `KClique` (L112), +22 more |
| [`Supersat.lean`](Supersat.lean) | 271 | Supersat: `𝒴`-avoiding embeddings into dense `r`-graphs (Theorem 3.2) — `numComp_image` (L66), `card_biUnion_image` (L71), `ComponentBound.pullback` (L78), `supersat` (L137) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=57 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.
- For an unconditional reading only: the truth of the four explicit hypotheses `RodlSchachtRegularity`, `RodlSchachtCounting`, `CFKOExtension` and `KRSDenseCountingExtension` as formulated in `Challenge.lean`. Lean checks only that they imply the conclusion; justifying the formulations against the cited published theorems is a mathematical obligation outside Lean.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms CubicSize.main_target'
```
