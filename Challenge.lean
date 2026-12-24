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
