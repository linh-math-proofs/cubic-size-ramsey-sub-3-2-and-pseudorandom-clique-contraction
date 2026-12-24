module

public import EmbedDefs

@[expose] public section

/-! # EmbedCaseB: shared set-up of Proposition 3.1 and Case (b)

Section 3.2 of the source proof (Proposition 3.1).  This module fixes the common vocabulary of
the strong induction proving inequality (3.1) and states Case (b).

* `resErase U h f`: the restriction `φ|_{U ∖ {h}}` of a map defined on `U`.
* `Eall … U h`: `𝓔_all(U)`, copies of `(∂H)[U]` whose restriction to `U ∖ {h}` lies in
  `Φ_𝒴(U ∖ {h})`; `Ebad … U h := 𝓔_all(U) ∖ Φ_𝒴(U)`.
* `compOf H U h`: the vertex set of the connected component `𝒞` of `h` in `(∂H)[U]`
  (connectivity in the 2-section, i.e. pairs of `U` inside a common edge of `H`).
* `Step31 … U`: inequality (3.1) for `U` and every `h ∈ U`.
* `Basic31`: the standing hypotheses of Proposition 3.1 (class size, parameter bounds,
  `r`-partite `H` of maximum degree `≤ Δ`, `v(H) ≤ c s`).
* `CountsAt`, `ExtendsAt`, `DenseAt`: the conclusions of the counting lemma, the extension
  lemma and the dense counting/extension lemmas (CFKO 2009 §4; Rödl–Schacht 2007;
  Kohayakawa–Rödl–Skokan 2002) for the fixed host complex `G`, on complexes of order `≤ L`.
* Relabelling (`finEmb`, `relabel`, `countsAt_induced`, `extendsAt_induced`): transport of
  those statements from complexes on `Fin ℓ` to induced subcomplexes `K[S]`, `S ⊆ Fin m`.
* `step_factor_ge`: inequality (3.2), `(1 - α') · stepFactor ≥ β_min s`.
* `caseB_Eall_lower`: inequality (3.3) in Case (b), `2 ≤ |𝒞| < Δ_cx^5`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Restriction, `𝓔_all`, `𝓔_bad` -/

/-- The restriction `φ|_{U ∖ {h}}` of a map `φ` defined on `U`. -/
def resErase (U : Finset (Fin m)) (h : Fin m) (f : {x // x ∈ U} → Fin N) :
    {x // x ∈ U.erase h} → Fin N :=
  fun x => f ⟨x.1, Finset.mem_of_mem_erase x.2⟩

/-- Restriction to a subset `T ⊆ S`. -/
def resSub {S T : Finset (Fin m)} (hTS : T ⊆ S) (f : {x // x ∈ S} → Fin N) :
    {x // x ∈ T} → Fin N :=
  fun x => f ⟨x.1, hTS x.2⟩

/-- `𝓔_all(U)`: partition-respecting copies of `(∂H)[U]` in `G` whose restriction to
`U ∖ {h}` lies in `Φ_𝒴(U ∖ {h})`. -/
def Eall (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) : Set ({x // x ∈ U} → Fin N) :=
  {f | f ∈ Copies r cls G ψ (bdry H) U ∧ resErase U h f ∈ Phi cls G ψ H 𝒴 (U.erase h)}

/-- `𝓔_bad(U) = 𝓔_all(U) ∖ Φ_𝒴(U)`. -/
def Ebad (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) : Set ({x // x ∈ U} → Fin N) :=
  Eall cls G ψ H 𝒴 U h \ Phi cls G ψ H 𝒴 U

/-! ## Components of `(∂H)[U]` -/

/-- Adjacency in the 2-section of `(∂H)[U]`: distinct vertices of `U` in a common edge of `H`. -/
def adj2 (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (x y : Fin m) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e

/-- The vertex set `V(𝒞)` of the connected component of `h` in `(∂H)[U]`. -/
noncomputable def compOf (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    Finset (Fin m) := by
  classical
  exact U.filter (fun y => Relation.ReflTransGen (adj2 H U) h y)

/-! ## Inequality (3.1) and the standing hypotheses -/

/-- Inequality (3.1) for `U` and every `h ∈ U`:
`σ(U) ≥ (1 - α') · s ∏_{i=2}^r d_i^{e_i((∂H)[U]) - e_i((∂H)[U ∖ {h}])} · σ(U ∖ {h})`. -/
def Step31 (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (d : ℕ → ℝ) (s : ℕ) (α' : ℝ) (U : Finset (Fin m)) : Prop :=
  ∀ h ∈ U, (1 - α') * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) ≤
    (sigma cls G ψ H 𝒴 U : ℝ)

/-- The standing hypotheses of Proposition 3.1 for a fixed host complex `G` (classes of size
`s`), a fixed `r`-partite `r`-graph `H` on `Fin m` and fixed parameters. -/
structure Basic31 (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (Δ : ℕ) (d : ℕ → ℝ) (s : ℕ) (α' c : ℝ) : Prop where
  hr : 3 ≤ r
  hΔ : 2 ≤ Δ
  hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1
  hα' : 0 < α'
  hα'1 : α' ≤ 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5)
  hc0 : 0 < c
  hc : c ≤ α' / 8 * βmin r Δ d α'
  hs : 1 ≤ βmin r Δ d α' * s
  hcls : ClassesOfSize cls s
  hG : IsComplex cls r G
  hGr : (G r).Nonempty
  hψ : IsPartite ψ H
  hdeg : HDegLE Δ H
  hm : (m : ℝ) ≤ c * s

/-! ## Instantiated counting / extension statements -/

/-- Conclusion of the counting lemma (Rödl–Schacht 2007, Thm 9) for the fixed `G`, on every
`(r, r)`-complex of order `≤ L`, with error `β`. -/
def CountsAt (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (d : ℕ → ℝ) (s : ℕ)
    (β : ℝ) (L : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (clsW : Fin ℓ → Fin r) (K : ℕ → Set (Finset (Fin ℓ))), ℓ ≤ L →
    IsComplex clsW r K →
    |((Copies r cls G clsW K Finset.univ).ncard : ℝ) -
        (s : ℝ) ^ ℓ * ∏ i ∈ Finset.Icc 2 r, d i ^ (K i).ncard|
      ≤ β * ((s : ℝ) ^ ℓ * ∏ i ∈ Finset.Icc 2 r, d i ^ (K i).ncard)

/-- Conclusion of the extension lemma (CFKO 2009 §4) for the fixed `G`, on every
`(r, r)`-complex of order `≤ L`, with error `β`. -/
def ExtendsAt (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (d : ℕ → ℝ) (s : ℕ)
    (β : ℝ) (L : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (clsW : Fin ℓ → Fin r) (K : ℕ → Set (Finset (Fin ℓ))), ℓ ≤ L →
    IsComplex clsW r K → ∀ S : Finset (Fin ℓ), 1 ≤ S.card → S.card < ℓ →
    ({f₀ | f₀ ∈ Copies r cls G clsW K S ∧
        ¬ |((Extensions r cls G clsW K S f₀).ncard : ℝ) -
            (s : ℝ) ^ (ℓ - S.card) * ∏ i ∈ Finset.Icc 2 r,
              d i ^ ((K i).ncard - edgesIn K i S)|
          ≤ β * ((s : ℝ) ^ (ℓ - S.card) * ∏ i ∈ Finset.Icc 2 r,
              d i ^ ((K i).ncard - edgesIn K i S))}.ncard : ℝ)
      ≤ β * ((Copies r cls G clsW K S).ncard : ℝ)

/-- Conclusion of the dense counting and dense extension lemmas (Kohayakawa–Rödl–Skokan 2002,
Thm 6.5) for the levels `≤ r - 1` of the fixed `G`, on `(r, r-1)`-complexes of order `≤ L`. -/
def DenseAt (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (d : ℕ → ℝ) (s : ℕ)
    (β : ℝ) (L : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (clsW : Fin ℓ → Fin r) (K : ℕ → Set (Finset (Fin ℓ))), ℓ ≤ L →
    IsComplex clsW (r - 1) K →
    (|((Copies (r - 1) cls G clsW K Finset.univ).ncard : ℝ) -
        (s : ℝ) ^ ℓ * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ (K i).ncard|
      ≤ β * ((s : ℝ) ^ ℓ * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ (K i).ncard)) ∧
    ∀ S : Finset (Fin ℓ), 1 ≤ S.card → S.card < ℓ →
      ({f₀ | f₀ ∈ Copies (r - 1) cls G clsW K S ∧
          ¬ |((Extensions (r - 1) cls G clsW K S f₀).ncard : ℝ) -
              (s : ℝ) ^ (ℓ - S.card) * ∏ i ∈ Finset.Icc 2 (r - 1),
                d i ^ ((K i).ncard - edgesIn K i S)|
            ≤ β * ((s : ℝ) ^ (ℓ - S.card) * ∏ i ∈ Finset.Icc 2 (r - 1),
                d i ^ ((K i).ncard - edgesIn K i S))}.ncard : ℝ)
        ≤ β * ((Copies (r - 1) cls G clsW K S).ncard : ℝ)

/-! ## Relabelling induced subcomplexes `K[S]` to `Fin |S|` -/

/-- The order embedding `Fin |S| ↪ Fin m` enumerating `S`. -/
noncomputable def finEmb (S : Finset (Fin m)) : Fin S.card ↪ Fin m :=
  ⟨fun j => (S.equivFin.symm j).1, fun _ _ hab => S.equivFin.symm.injective (Subtype.ext hab)⟩

/-- The induced subcomplex `K[S]`, relabelled onto `Fin |S|`. -/
def relabel (K : ℕ → Set (Finset (Fin m))) (S : Finset (Fin m)) :
    ℕ → Set (Finset (Fin S.card)) :=
  fun i => {e | e.map (finEmb S) ∈ K i}

/-- `K[S]` is again a complex (with classes `ψ ∘ finEmb S`). -/
lemma relabel_isComplex {ψ : Fin m → Fin r} {top : ℕ} {K : ℕ → Set (Finset (Fin m))}
    (hK : IsComplex ψ top K) (S : Finset (Fin m)) :
    IsComplex (ψ ∘ finEmb S) top (relabel K S) := by
  obtain ⟨h1, h2, h3⟩ := hK
  refine ⟨fun i hi hit e he => ?_, fun v => ?_, fun i hi hit e he T hT hTc => ?_⟩
  · obtain ⟨hc, hcr⟩ := h1 i hi hit _ he
    refine ⟨by simpa using hc, fun a ha b hb hab => ?_⟩
    exact (finEmb S).injective (hcr (by simpa using ha) (by simpa using hb) hab)
  · show ({v} : Finset (Fin S.card)).map (finEmb S) ∈ K 1
    simpa using h2 (finEmb S v)
  · show T.map (finEmb S) ∈ K (i - 1)
    exact h3 i hi hit _ he _ (Finset.map_subset_map.mpr hT) (by simpa using hTc)

/-- The `i`-edges of the relabelled `K[S]` are counted by `e_i(K[S])`. -/
lemma relabel_ncard (K : ℕ → Set (Finset (Fin m))) (S : Finset (Fin m)) (i : ℕ) :
    (relabel K S i).ncard = edgesIn K i S := by
  classical
  have hrange : ∀ x ∈ S, ∃ j, finEmb S j = x := fun x hx =>
    ⟨S.equivFin ⟨x, hx⟩, by show (S.equivFin.symm (S.equivFin ⟨x, hx⟩)).1 = x; simp⟩
  have himg : (fun e : Finset (Fin S.card) => e.map (finEmb S)) '' relabel K S i =
      {e | e ∈ K i ∧ e ⊆ S} := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      refine ⟨he', fun x hx => ?_⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
      exact (S.equivFin.symm j).2
    · rintro ⟨he, hS⟩
      refine ⟨e.preimage (finEmb S) (finEmb S).injective.injOn, ?_, ?_⟩
      · have : (e.preimage (finEmb S) (finEmb S).injective.injOn).map (finEmb S) = e := by
          ext x
          simp only [Finset.mem_map, Finset.mem_preimage]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            obtain ⟨j, rfl⟩ := hrange x (hS hx)
            exact ⟨j, hx, rfl⟩
        show _ ∈ K i
        rw [this]; exact he
      · ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          obtain ⟨j, rfl⟩ := hrange x (hS hx)
          exact ⟨j, hx, rfl⟩
  unfold edgesIn
  rw [← himg, Set.ncard_image_of_injective _ (Finset.map_injective (finEmb S))]

/-! ### Transport along an embedding `Fin ℓ ↪ Fin m` -/

/-- Two sets in bijection via an equivalence have the same `ncard`. -/
lemma ncard_eq_of_equiv {X Y : Type*} (Φ : X ≃ Y) {P : Set X} {Q : Set Y}
    (h : ∀ x, x ∈ P ↔ Φ x ∈ Q) : P.ncard = Q.ncard := by
  have hQ : Q = Φ '' P := by
    rw [Equiv.image_eq_preimage_symm]
    ext y
    simp only [Set.mem_preimage]
    rw [h, Equiv.apply_symm_apply]
  rw [hQ, Set.ncard_image_of_injective _ Φ.injective]

/-- The subtype equivalence `B ≃ A` induced by `emb` when `A = emb(B)`. -/
noncomputable def subEquiv {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) :
    {y // y ∈ B} ≃ {x // x ∈ A} :=
  Equiv.ofBijective (fun y => ⟨emb y.1, (hA _).2 ⟨y.1, y.2, rfl⟩⟩)
    ⟨fun a b hab => Subtype.ext (emb.injective (congrArg Subtype.val hab)), fun x => by
      obtain ⟨y, hy, hxy⟩ := (hA x.1).1 x.2
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩⟩

lemma subEquiv_val {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) (y : {y // y ∈ B}) :
    (subEquiv emb hA y).1 = emb y.1 := rfl

/-- Pulling maps on `A` back to maps on `B`. -/
noncomputable def pullEquiv {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) :
    ({x // x ∈ A} → Fin N) ≃ ({y // y ∈ B} → Fin N) :=
  (subEquiv emb hA).symm.arrowCongr (Equiv.refl _)

lemma pullEquiv_apply {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) (f : {x // x ∈ A} → Fin N)
    (y : {y // y ∈ B}) : pullEquiv emb hA f y = f (subEquiv emb hA y) := by
  simp [pullEquiv, Equiv.arrowCongr_apply]

lemma imageOn_pull {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) (f : {x // x ∈ A} → Fin N)
    (e : Finset (Fin ℓ)) :
    imageOn B (pullEquiv emb hA f) e = imageOn A f (e.map emb) := by
  ext z
  rw [mem_imageOn, mem_imageOn]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨subEquiv emb hA y, Finset.mem_map_of_mem _ hy, (pullEquiv_apply emb hA f y).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (subEquiv emb hA).surjective x
    refine ⟨y, ?_, pullEquiv_apply emb hA f y⟩
    rw [subEquiv_val] at hx
    exact (Finset.mem_map' emb).1 hx

lemma map_preimage_eq {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) {e : Finset (Fin m)}
    (he : e ⊆ A) : (e.preimage emb emb.injective.injOn).map emb = e := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    obtain ⟨j, -, rfl⟩ := (hA x).1 (he hx)
    exact ⟨j, hx, rfl⟩

lemma preimage_subset {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) {e : Finset (Fin m)}
    (he : e ⊆ A) : e.preimage emb emb.injective.injOn ⊆ B := by
  intro y hy
  rw [Finset.mem_preimage] at hy
  obtain ⟨y', hy', hyy⟩ := (hA _).1 (he hy)
  rwa [← emb.injective hyy]

lemma map_subset_of {ℓ : ℕ} (emb : Fin ℓ ↪ Fin m) {A : Finset (Fin m)}
    {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) {e : Finset (Fin ℓ)}
    (he : e ⊆ B) : e.map emb ⊆ A := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  exact (hA _).2 ⟨y, he hy, rfl⟩

/-- Copies transport along `emb`: `f` is a copy of `K[A]` iff its pullback is a copy of the
pulled-back complex on `B`. -/
lemma mem_copies_pull {ℓ : ℕ} (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (top : ℕ) (K : ℕ → Set (Finset (Fin m))) (emb : Fin ℓ ↪ Fin m)
    {A : Finset (Fin m)} {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x)
    (f : {x // x ∈ A} → Fin N) :
    f ∈ Copies top cls G ψ K A ↔
      pullEquiv emb hA f ∈ Copies top cls G (ψ ∘ emb) (fun i => {e | e.map emb ∈ K i}) B := by
  have hcomp : (pullEquiv emb hA f : {y // y ∈ B} → Fin N) = f ∘ subEquiv emb hA :=
    funext (pullEquiv_apply emb hA f)
  simp only [Copies, Set.mem_ofPred_eq]
  rw [hcomp, (subEquiv emb hA).injective_comp]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h y; exact h _
    · intro h x
      obtain ⟨y, rfl⟩ := (subEquiv emb hA).surjective x
      exact h y
  · constructor
    · intro h i hi hit e he heB
      rw [← hcomp, imageOn_pull]
      exact h i hi hit _ he (map_subset_of emb hA heB)
    · intro h i hi hit e he heA
      have h1 := h i hi hit (e.preimage emb emb.injective.injOn)
        (by show _ ∈ K i; rw [map_preimage_eq emb hA heA]; exact he)
        (preimage_subset emb hA heA)
      rw [← hcomp, imageOn_pull, map_preimage_eq emb hA heA] at h1
      exact h1

lemma edgesIn_pull {ℓ : ℕ} (K : ℕ → Set (Finset (Fin m))) (emb : Fin ℓ ↪ Fin m)
    {A : Finset (Fin m)} {B : Finset (Fin ℓ)} (hA : ∀ x, x ∈ A ↔ ∃ y ∈ B, emb y = x) (i : ℕ) :
    edgesIn (fun i => {e | e.map emb ∈ K i}) i B = edgesIn K i A := by
  classical
  have himg : (fun e : Finset (Fin ℓ) => e.map emb) ''
      {e | e ∈ {e : Finset (Fin ℓ) | e.map emb ∈ K i} ∧ e ⊆ B} = {e | e ∈ K i ∧ e ⊆ A} := by
    ext e
    constructor
    · rintro ⟨e', ⟨he', hB⟩, rfl⟩
      exact ⟨he', map_subset_of emb hA hB⟩
    · rintro ⟨he, hS⟩
      refine ⟨e.preimage emb emb.injective.injOn, ⟨?_, preimage_subset emb hA hS⟩,
        map_preimage_eq emb hA hS⟩
      show _ ∈ K i
      rw [map_preimage_eq emb hA hS]; exact he
  unfold edgesIn
  rw [← himg, Set.ncard_image_of_injective _ (Finset.map_injective emb)]

lemma finEmb_range (S : Finset (Fin m)) :
    ∀ x, x ∈ S ↔ ∃ y ∈ (Finset.univ : Finset (Fin S.card)), finEmb S y = x := by
  intro x
  constructor
  · intro hx
    exact ⟨S.equivFin ⟨x, hx⟩, Finset.mem_univ _,
      by show (S.equivFin.symm (S.equivFin ⟨x, hx⟩)).1 = x; simp⟩
  · rintro ⟨y, -, rfl⟩
    exact (S.equivFin.symm y).2

/-- Copies of `K[S]` in `G` correspond to copies of the relabelled complex. -/
lemma copies_relabel (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (top : ℕ) (K : ℕ → Set (Finset (Fin m))) (S : Finset (Fin m)) :
    (Copies top cls G ψ K S).ncard =
      (Copies top cls G (ψ ∘ finEmb S) (relabel K S) Finset.univ).ncard :=
  ncard_eq_of_equiv (pullEquiv (N := N) (finEmb S) (finEmb_range S))
    (mem_copies_pull cls G ψ top K (finEmb S) (finEmb_range S))

/-- Counting on induced subcomplexes: `|K[S]|_G = (1 ± β) s^{|S|} ∏ d_i^{e_i(K[S])}`. -/
lemma countsAt_induced {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ}
    {s : ℕ} {β : ℝ} {L : ℕ} (hC : CountsAt cls G d s β L) {ψ : Fin m → Fin r}
    {K : ℕ → Set (Finset (Fin m))} (hK : IsComplex ψ r K) (S : Finset (Fin m))
    (hS : S.card ≤ L) :
    |((Copies r cls G ψ K S).ncard : ℝ) -
        (s : ℝ) ^ S.card * ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn K i S|
      ≤ β * ((s : ℝ) ^ S.card * ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn K i S) := by
  have h := hC S.card (ψ ∘ finEmb S) (relabel K S) hS (relabel_isComplex hK S)
  simp only [relabel_ncard] at h
  rw [copies_relabel]
  exact h

/-- Extensions from `K[T]` to `K[S]` (`T ⊆ S`) of a fixed copy `f₀` of `K[T]`. -/
def ExtTo {cls : Fin N → Fin r} (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (K : ℕ → Set (Finset (Fin m))) {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) : Set ({x // x ∈ S} → Fin N) :=
  {f | f ∈ Copies r cls G ψ K S ∧ resSub hTS f = f₀}

lemma preimage_range {S T : Finset (Fin m)} (hTS : T ⊆ S) :
    ∀ x, x ∈ T ↔ ∃ y ∈ T.preimage (finEmb S) (finEmb S).injective.injOn, finEmb S y = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, -, rfl⟩ := (finEmb_range S x).1 (hTS hx)
    exact ⟨y, by rwa [Finset.mem_preimage], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [Finset.mem_preimage] at hy

/-- Extensions of `f₀` to `K[S]` correspond to extensions of its relabelling. -/
lemma extTo_ncard {cls : Fin N → Fin r} (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (K : ℕ → Set (Finset (Fin m))) {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) :
    (ExtTo (cls := cls) G ψ K hTS f₀).ncard =
      (Extensions r cls G (ψ ∘ finEmb S) (relabel K S)
        (T.preimage (finEmb S) (finEmb S).injective.injOn)
        (pullEquiv (finEmb S) (preimage_range hTS) f₀)).ncard := by
  refine ncard_eq_of_equiv (pullEquiv (finEmb S) (finEmb_range S)) (fun f => ?_)
  simp only [ExtTo, Extensions, Set.mem_ofPred_eq]
  refine and_congr (mem_copies_pull cls G ψ r K (finEmb S) (finEmb_range S) f) ?_
  rw [funext_iff]
  simp only [resSub, pullEquiv_apply]
  constructor
  · intro h y
    exact h (subEquiv (finEmb S) (preimage_range hTS) y)
  · intro h x
    obtain ⟨y, rfl⟩ := (subEquiv (finEmb S) (preimage_range hTS)).surjective x
    exact h y

/-- Extension on induced subcomplexes: all but `β |K[T]|_G` copies `f₀` of `K[T]` have
`(1 ± β) s^{|S|-|T|} ∏ d_i^{e_i(K[S]) - e_i(K[T])}` extensions to `K[S]`. -/
lemma extendsAt_induced {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ}
    {s : ℕ} {β : ℝ} {L : ℕ} (hE : ExtendsAt cls G d s β L) {ψ : Fin m → Fin r}
    {K : ℕ → Set (Finset (Fin m))} (hK : IsComplex ψ r K) {S T : Finset (Fin m)}
    (hTS : T ⊆ S) (hT : 1 ≤ T.card) (hTS' : T.card < S.card) (hS : S.card ≤ L) :
    ({f₀ | f₀ ∈ Copies r cls G ψ K T ∧
        ¬ |((ExtTo (cls := cls) G ψ K hTS f₀).ncard : ℝ) -
            (s : ℝ) ^ (S.card - T.card) * ∏ i ∈ Finset.Icc 2 r,
              d i ^ (edgesIn K i S - edgesIn K i T)|
          ≤ β * ((s : ℝ) ^ (S.card - T.card) * ∏ i ∈ Finset.Icc 2 r,
              d i ^ (edgesIn K i S - edgesIn K i T))}.ncard : ℝ)
      ≤ β * ((Copies r cls G ψ K T).ncard : ℝ) := by
  set B := T.preimage (finEmb S) (finEmb S).injective.injOn with hB
  have hBcard : B.card = T.card := by
    rw [← Finset.card_map (finEmb S), hB, map_preimage_eq (finEmb S) (finEmb_range S) hTS]
  have h := hE S.card (ψ ∘ finEmb S) (relabel K S) hS (relabel_isComplex hK S) B
    (by omega) (by omega)
  have hcop : (Copies r cls G ψ K T).ncard =
      (Copies r cls G (ψ ∘ finEmb S) (relabel K S) B).ncard :=
    ncard_eq_of_equiv (pullEquiv (finEmb S) (preimage_range hTS))
      (mem_copies_pull cls G ψ r K (finEmb S) (preimage_range hTS))
  have hedge : ∀ i, (relabel K S i).ncard - edgesIn (relabel K S) i B =
      edgesIn K i S - edgesIn K i T := fun i => by
    rw [relabel_ncard]
    exact congrArg _ (edgesIn_pull K (finEmb S) (preimage_range hTS) i)
  simp only [hBcard, hedge] at h
  rw [hcop]
  refine le_of_eq_of_le ?_ h
  congr 1
  exact_mod_cast ncard_eq_of_equiv (pullEquiv (finEmb S) (preimage_range hTS)) (fun f₀ => by
    simp only [Set.mem_ofPred_eq]
    rw [extTo_ncard G ψ K hTS f₀]
    exact and_congr (mem_copies_pull cls G ψ r K (finEmb S) (preimage_range hTS) f₀) Iff.rfl)

/-! ## Inequality (3.2) -/

/-- The new `i`-sets of `(∂H)[U]` created by adding `h` all contain `h`. -/
lemma edgesIn_sub_le (K : ℕ → Set (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (i : ℕ) :
    edgesIn K i U - edgesIn K i (U.erase h) ≤ {e | e ∈ K i ∧ e ⊆ U ∧ h ∈ e}.ncard := by
  have hsub : {e | e ∈ K i ∧ e ⊆ U} ⊆
      {e | e ∈ K i ∧ e ⊆ U.erase h} ∪ {e | e ∈ K i ∧ e ⊆ U ∧ h ∈ e} := by
    rintro e ⟨he, hU⟩
    by_cases hh : h ∈ e
    · exact Or.inr ⟨he, hU, hh⟩
    · refine Or.inl ⟨he, fun x hx => Finset.mem_erase.2 ⟨fun hxh => hh (hxh ▸ hx), hU hx⟩⟩
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_union_le _ _)
  unfold edgesIn
  omega

/-- An `i`-set (`i ≥ 2`) of `∂H` containing `h` lies inside an edge of `H` through `h`, so
there are at most `Δ · C(r-1, i-1)` of them. -/
lemma bdry_through_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (h : Fin m) {i : ℕ}
    (hi : 2 ≤ i) :
    {e | e ∈ bdry H i ∧ e ⊆ U ∧ h ∈ e}.ncard ≤ Δ * (r - 1).choose (i - 1) := by
  classical
  let F : Finset (Finset (Fin m)) := (H.filter (fun f => h ∈ f)).biUnion
    (fun f => ((f.erase h).powersetCard (i - 1)).image (insert h))
  have hsub : {e | e ∈ bdry H i ∧ e ⊆ U ∧ h ∈ e} ⊆ (F : Set (Finset (Fin m))) := by
    rintro e ⟨he, -, hh⟩
    have hi1 : i ≠ 1 := by omega
    simp only [bdry, hi1, ite_false, Set.mem_ofPred_eq] at he
    obtain ⟨hcard, f, hf, hef⟩ := he
    simp only [F, Finset.coe_biUnion, Finset.coe_filter, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_image, Finset.mem_powersetCard]
    refine ⟨f, ⟨hf, hef hh⟩, e.erase h, ⟨Finset.erase_subset_erase _ hef, ?_⟩,
      Finset.insert_erase hh⟩
    rw [Finset.card_erase_of_mem hh, hcard]
  calc _ ≤ (F : Set (Finset (Fin m))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ ∑ f ∈ H.filter (fun f => h ∈ f),
        (((f.erase h).powersetCard (i - 1)).image (insert h)).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ H.filter (fun f => h ∈ f), (r - 1).choose (i - 1) := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨hfH, hhf⟩ := Finset.mem_filter.1 hf
        refine Finset.card_image_le.trans (le_of_eq ?_)
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hhf, (hψ f hfH).1]
    _ = (H.filter (fun f => h ∈ f)).card * (r - 1).choose (i - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Δ * (r - 1).choose (i - 1) := Nat.mul_le_mul_right _ (hdeg h)

/-- Inequality (3.2) for `r ≥ 2`. -/
lemma step_factor_ge_of_two_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    {d : ℕ → ℝ} {α' : ℝ} (hr : 2 ≤ r) (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H)
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hα'1 : α' ≤ 1) (s : ℕ)
    (U : Finset (Fin m)) (h : Fin m) :
    βmin r Δ d α' * s ≤ (1 - α') * stepFactor r d s H U h := by
  have hexp : ∀ i ∈ Finset.Icc 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) ≤
      d i ^ (edgesIn (bdry H) i U - edgesIn (bdry H) i (U.erase h)) := by
    intro i hi
    obtain ⟨hi2, hir⟩ := Finset.mem_Icc.1 hi
    exact pow_le_pow_of_le_one (hd i hi2 hir).1.le (hd i hi2 hir).2
      ((edgesIn_sub_le _ U h i).trans (bdry_through_le hψ hdeg U h hi2))
  have hprod := Finset.prod_le_prod₀ (fun i hi => by
      obtain ⟨hi2, hir⟩ := Finset.mem_Icc.1 hi
      exact pow_nonneg (hd i hi2 hir).1.le _) hexp
  rw [← Finset.insert_right_Ico hr, Finset.prod_insert Finset.right_notMem_Ico,
    Finset.prod_insert Finset.right_notMem_Ico, Nat.choose_self, mul_one] at hprod
  unfold βmin stepFactor
  rw [← Finset.insert_right_Ico hr, Finset.prod_insert Finset.right_notMem_Ico]
  have h1 : 0 ≤ 1 - α' := by linarith
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hprod (mul_nonneg h1 hs)]

/-- Inequality (3.2): adding one vertex `h` to `U ∖ {h}` costs at most the density factor of
`β_min`, i.e. `(1 - α') · stepFactor ≥ β_min · s`. -/
lemma step_factor_ge {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ} {d : ℕ → ℝ}
    {α' : ℝ} (hr : 2 ≤ r) (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H)
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hα'1 : α' ≤ 1) (s : ℕ)
    (U : Finset (Fin m)) (h : Fin m) (_hh : h ∈ U) :
    βmin r Δ d α' * s ≤ (1 - α') * stepFactor r d s H U h :=
  step_factor_ge_of_two_le hr hψ hdeg hd hα'1 s U h

end CubicSize
