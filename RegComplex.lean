module

public import Slice

@[expose] public section

/-! # RegComplex: the regular complex on the clusters of `e₀` (Theorem 3.2, Step 2c)

Transport of regularity along an injection (`kClique_image`, `IsRegular.comap`) and the
construction of the `(r, r-1)`-complex on the clusters of the surviving edge `e₀`, re-indexed
on `Fin (r * s)`.
-/

namespace CubicSize

/-! ## Transport of regularity along an injection -/

/-- `K_j` commutes with pushing a `(j-1)`-graph forward along an injection (`j ≥ 2`). -/
private lemma kClique_image {M N : ℕ} (ι : Fin M → Fin N) (hι : Function.Injective ι)
    {cr : Finset (Fin N) → Prop} {cr' : Finset (Fin M) → Prop}
    (hcr : ∀ S, cr' S ↔ cr (S.image ι)) {j : ℕ} (hj : 2 ≤ j) (Q : Set (Finset (Fin M))) :
    KClique cr j ((fun T => T.image ι) '' Q) = (fun S => S.image ι) '' KClique cr' j Q := by
  classical
  ext S
  constructor
  · rintro ⟨hcard, hcrS, hsub⟩
    -- every vertex of `S` lies in the range of `ι`
    have hrange : ∀ x ∈ S, ∃ y, ι y = x := by
      intro x hx
      have : 1 < S.card := by omega
      obtain ⟨y, hyS, hyx⟩ := Finset.exists_mem_ne this x
      have hT := hsub (S.erase y) (Finset.erase_subset _ _)
        (by rw [Finset.card_erase_of_mem hyS]; omega)
      obtain ⟨T', -, hT'⟩ := hT
      have : x ∈ T'.image ι := by simp only at hT'; rw [hT']; exact Finset.mem_erase.2 ⟨Ne.symm hyx, hx⟩
      obtain ⟨y', -, hy'⟩ := Finset.mem_image.1 this
      exact ⟨y', hy'⟩
    set S' : Finset (Fin M) := Finset.univ.filter (fun y => ι y ∈ S) with hS'
    have himg : S'.image ι = S := by
      ext x
      simp only [hS', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; obtain ⟨y, rfl⟩ := hrange x hx; exact ⟨y, hx, rfl⟩
    refine ⟨S', ⟨?_, ?_, ?_⟩, himg⟩
    · rw [← hcard, ← himg, Finset.card_image_of_injective _ hι]
    · rw [hcr, himg]; exact hcrS
    · intro T' hT' hc
      have hmem := hsub (T'.image ι) (by rw [← himg]; exact Finset.image_subset_image hT')
        (by rw [Finset.card_image_of_injective _ hι]; exact hc)
      obtain ⟨T'', hT'', he⟩ := hmem
      simp only at he
      have : T'' = T' := Finset.image_injective hι he
      exact this ▸ hT''
  · rintro ⟨S', ⟨hcard, hcrS, hsub⟩, rfl⟩
    refine ⟨by rw [Finset.card_image_of_injective _ hι, hcard], (hcr S').1 hcrS, ?_⟩
    intro T hT hc
    set T' : Finset (Fin M) := S'.filter (fun y => ι y ∈ T) with hT'
    have himg : T'.image ι = T := by
      ext x
      simp only [hT', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hT hx)
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
    refine ⟨T', hsub T' (Finset.filter_subset _ _) ?_, himg⟩
    rw [← himg, Finset.card_image_of_injective _ hι] at hc; exact hc

/-- Transport of `(d, δ, r)`-regularity along an injection `ι : Fin M → Fin N` whose range
covers the vertices of `P` (`j ≥ 2`): pull back `G` and `P` by `S ↦ ι(S)`. -/
private lemma IsRegular.comap {M N : ℕ} (ι : Fin M → Fin N) (hι : Function.Injective ι)
    {cr : Finset (Fin N) → Prop} {cr' : Finset (Fin M) → Prop}
    (hcr : ∀ S, cr' S ↔ cr (S.image ι)) {j : ℕ} (hj : 2 ≤ j) {G P : Set (Finset (Fin N))}
    (hP : ∀ T ∈ P, ∀ x ∈ T, ∃ y, ι y = x) {d δ : ℝ} {r : ℕ}
    (h : IsRegular cr j G P d δ r) :
    IsRegular cr' j {S | S.image ι ∈ G} {T | T.image ι ∈ P} d δ r := by
  classical
  intro Q' hQ' hK
  set f : Finset (Fin M) → Finset (Fin N) := fun T => T.image ι with hf
  have hfi : Function.Injective f := Finset.image_injective hι
  have hPimg : f '' {T | T.image ι ∈ P} = P := by
    ext T
    constructor
    · rintro ⟨T', hT', rfl⟩; exact hT'
    · intro hT
      refine ⟨Finset.univ.filter (fun y => ι y ∈ T), ?_, ?_⟩ <;>
      · have he : (Finset.univ.filter (fun y => ι y ∈ T)).image ι = T := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; obtain ⟨y, rfl⟩ := hP T hT x hx; exact ⟨y, hx, rfl⟩
        first
          | (show _ ∈ P; rw [he]; exact hT)
          | exact he
  have hKP : (KClique cr j P).ncard = (KClique cr' j {T | T.image ι ∈ P}).ncard := by
    conv_lhs => rw [← hPimg]
    rw [kClique_image ι hι hcr hj, Set.ncard_image_of_injective _ hfi]
  have hU : (⋃ i, KClique cr j (f '' Q' i)) = f '' ⋃ i, KClique cr' j (Q' i) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr fun i => kClique_image ι hι hcr hj (Q' i)
  have hUc : (⋃ i, KClique cr j (f '' Q' i)).ncard = (⋃ i, KClique cr' j (Q' i)).ncard := by
    rw [hU, Set.ncard_image_of_injective _ hfi]
  have hGc : (G ∩ ⋃ i, KClique cr j (f '' Q' i)).ncard =
      ({S | S.image ι ∈ G} ∩ ⋃ i, KClique cr' j (Q' i)).ncard := by
    rw [hU, ← Set.ncard_image_of_injective _ hfi, Set.image_inter hfi]
    congr 1
    ext S
    constructor
    · rintro ⟨hS, hS'⟩
      obtain ⟨S', hS'U, rfl⟩ := hS'
      exact ⟨⟨S', hS, rfl⟩, ⟨S', hS'U, rfl⟩⟩
    · rintro ⟨⟨S', hS, rfl⟩, hS'⟩; exact ⟨hS, hS'⟩
  have hsubP : ∀ i, f '' Q' i ⊆ P := fun i => by
    rw [← hPimg]; exact Set.image_mono (hQ' i)
  have := h (fun i => f '' Q' i) hsubP (by rw [hKP, hUc]; exact hK)
  rwa [hGc, hUc] at this


/-! ## Step 2c: cluster sets of parts -/

/-- In a family of partitions, the label of a crossing `j`-set (`1 ≤ j ≤ k-1`) determines its set
of clusters (one inclusion). -/
private lemma label_clusters_sub {m r : ℕ} {a : ℕ → ℕ} {part : ℕ → Finset (Fin m) → ℕ}
    (hfam : IsFamilyOfPartitions r a part) {j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r) :
    ∀ T T' : Finset (Fin m), T.card = j → T'.card = j →
      Crossing (cluster part) T → Crossing (cluster part) T' → part j T = part j T' →
      T.image (cluster part) ⊆ T'.image (cluster part) := by
  classical
  induction j, hj using Nat.le_induction with
  | base =>
    intro T T' hT hT' _ _ he
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hT
    obtain ⟨u', rfl⟩ := Finset.card_eq_one.1 hT'
    have : cluster part u = cluster part u' := he
    simp [this]
  | succ j hj ih =>
    intro T T' hT hT' hcT hcT' he
    have hb := (hfam.2 (j + 1) (by omega) hjr).1 T T' hT hT' hcT hcT' he
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) u
    have hUc : (T.erase w).card = j := by rw [Finset.card_erase_of_mem hw]; omega
    have huU : u ∈ T.erase w := Finset.mem_erase.2 ⟨Ne.symm hwu, hu⟩
    have hmem : part j (T.erase w) ∈ below part (j + 1) T' := by
      rw [← hb]
      unfold below
      simp only [Nat.add_sub_cancel]
      exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.erase_subset _ _, hUc⟩)
    unfold below at hmem
    simp only [Nat.add_sub_cancel, Finset.mem_image, Finset.mem_powersetCard] at hmem
    obtain ⟨U', ⟨hU'T, hU'c⟩, hU'⟩ := hmem
    have hsub := ih (by omega) (T.erase w) U' hUc hU'c
      (Set.InjOn.mono (Finset.coe_subset.2 (Finset.erase_subset w T)) hcT)
      (Set.InjOn.mono (Finset.coe_subset.2 hU'T) hcT') hU'.symm
    obtain ⟨z, hz, hzu⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem _ huU))
    exact Finset.mem_image.2 ⟨z, hU'T hz, hzu⟩

/-- Symmetric form of `label_clusters_sub`. -/
private lemma label_clusters {m r : ℕ} {a : ℕ → ℕ} {part : ℕ → Finset (Fin m) → ℕ}
    (hfam : IsFamilyOfPartitions r a part) {j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    {T T' : Finset (Fin m)} (hT : T.card = j) (hT' : T'.card = j)
    (hcT : Crossing (cluster part) T) (hcT' : Crossing (cluster part) T')
    (he : part j T = part j T') :
    T.image (cluster part) = T'.image (cluster part) :=
  Finset.Subset.antisymm (label_clusters_sub hfam hj hjr T T' hT hT' hcT hcT' he)
    (label_clusters_sub hfam hj hjr T' T hT' hT hcT' hcT he.symm)

/-- Two subsets of a set on which `f` is injective with equal images are equal. -/
private lemma eq_of_image_eq {α β : Type*} [DecidableEq β] {f : α → β} {s : Set α}
    (hf : Set.InjOn f s) {A B : Finset α} (hA : (A : Set α) ⊆ s) (hB : (B : Set α) ⊆ s)
    (h : A.image f = B.image f) : A = B := by
  classical
  have key : ∀ {A B : Finset α}, (A : Set α) ⊆ s → (B : Set α) ⊆ s → A.image f = B.image f →
      A ⊆ B := by
    intro A B hA hB h x hx
    have : f x ∈ B.image f := h ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
    rwa [← hf (hB hy) (hA hx) hyx]
  exact Finset.Subset.antisymm (key hA hB h) (key hB hA h.symm)

/-! ## Step 2c: the re-indexing context -/

/-- The candidate complex: level `j` consists of the crossing `j`-sets `S` whose image `ι(S)`
lies in the same part of `P^(j)` as the matching `j`-subset `τ(S)` of `e₀`. -/
private def cplx {m N : ℕ} {r : ℕ} (part : ℕ → Finset (Fin m) → ℕ) (cls : Fin N → Fin r)
    (ι τ : Fin N → Fin m) (j : ℕ) : Set (Finset (Fin N)) :=
  {S | S.card = j ∧ Crossing cls S ∧ part j (S.image ι) = part j (S.image τ)}

/-- Re-indexing data: `ι` embeds the `r` clusters of `e₀ = v([r])` (block `c` onto the cluster of
`v c`), `τ = v ∘ cls` sends a vertex to the vertex of `e₀` in its cluster. -/
private structure Ctx {m N : ℕ} (r : ℕ) (a : ℕ → ℕ) (part : ℕ → Finset (Fin m) → ℕ)
    (e₀ : Finset (Fin m)) (cls : Fin N → Fin r) (ι τ : Fin N → Fin m) (v : Fin r → Fin m) :
    Prop where
  fam : IsFamilyOfPartitions r a part
  cr : Crossing (cluster part) e₀
  inj : Function.Injective ι
  vinj : Function.Injective v
  vmem : ∀ c, v c ∈ e₀
  τdef : ∀ x, τ x = v (cls x)
  cl : ∀ x, cluster part (ι x) = cluster part (τ x)
  range : ∀ u, ∀ w ∈ e₀, cluster part u = cluster part w → ∃ x, ι x = u

namespace Ctx

variable {m N r : ℕ} {a : ℕ → ℕ} {part : ℕ → Finset (Fin m) → ℕ} {e₀ : Finset (Fin m)}
  {cls : Fin N → Fin r} {ι τ : Fin N → Fin m} {v : Fin r → Fin m}

private lemma τmem (hC : Ctx r a part e₀ cls ι τ v) (x : Fin N) : τ x ∈ e₀ := by
  rw [hC.τdef]; exact hC.vmem _

private lemma image_τ_sub (hC : Ctx r a part e₀ cls ι τ v) (S : Finset (Fin N)) :
    S.image τ ⊆ e₀ := by
  intro u hu
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
  exact hC.τmem x

private lemma image_τ_eq (hC : Ctx r a part e₀ cls ι τ v) (S : Finset (Fin N)) :
    S.image τ = (S.image cls).image v := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun x _ => hC.τdef x)

private lemma τ_eq_iff (hC : Ctx r a part e₀ cls ι τ v) (x y : Fin N) :
    τ x = τ y ↔ cls x = cls y := by
  rw [hC.τdef, hC.τdef]; exact hC.vinj.eq_iff

private lemma crossing_sub (hC : Ctx r a part e₀ cls ι τ v) {U : Finset (Fin m)} (hU : U ⊆ e₀) :
    Crossing (cluster part) U :=
  Set.InjOn.mono (Finset.coe_subset.2 hU) hC.cr

private lemma clusters_image (hC : Ctx r a part e₀ cls ι τ v) (S : Finset (Fin N)) :
    (S.image τ).image (cluster part) = (S.image ι).image (cluster part) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr (fun x _ => (hC.cl x).symm)

/-- Crossing sets correspond under `ι`. -/
private lemma crossing_iff (hC : Ctx r a part e₀ cls ι τ v) (S : Finset (Fin N)) :
    Crossing cls S ↔ Crossing (cluster part) (S.image ι) := by
  classical
  unfold Crossing
  rw [Finset.coe_image]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have h1 : cluster part (τ x) = cluster part (τ y) := by rw [← hC.cl, ← hC.cl]; exact hxy
    have h2 : τ x = τ y := hC.cr (hC.τmem x) (hC.τmem y) h1
    rw [h (by exact hx) (by exact hy) ((hC.τ_eq_iff x y).1 h2)]
  · intro h x hx y hy hxy
    have h1 : cluster part (ι x) = cluster part (ι y) := by
      rw [hC.cl, hC.cl, (hC.τ_eq_iff x y).2 hxy]
    exact hC.inj (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)

private lemma card_image_τ (hC : Ctx r a part e₀ cls ι τ v) {S : Finset (Fin N)}
    (hS : Crossing cls S) : (S.image τ).card = S.card :=
  Finset.card_image_of_injOn (fun x hx y hy h => hS hx hy ((hC.τ_eq_iff x y).1 h))

private lemma card_image_ι (hC : Ctx r a part e₀ cls ι τ v) (S : Finset (Fin N)) :
    (S.image ι).card = S.card :=
  Finset.card_image_of_injective _ hC.inj

/-- The key rigidity: a `j`-subset `U` of `e₀` in the same part as `ι(S)` is `τ(S)`. -/
private lemma eq_image_τ (hC : Ctx r a part e₀ cls ι τ v) {j : ℕ} (hj : 1 ≤ j) (hjr : j + 1 ≤ r)
    {S : Finset (Fin N)} (hS : S.card = j) (hcS : Crossing cls S) {U : Finset (Fin m)}
    (hU : U ⊆ e₀) (hUc : U.card = j) (h : part j U = part j (S.image ι)) : U = S.image τ := by
  classical
  have hcl := label_clusters hC.fam hj hjr hUc (by rw [hC.card_image_ι, hS]) (hC.crossing_sub hU)
    ((hC.crossing_iff S).1 hcS) h
  rw [← hC.clusters_image] at hcl
  exact eq_of_image_eq hC.cr (Finset.coe_subset.2 hU) (Finset.coe_subset.2 (hC.image_τ_sub S)) hcl

/-- Every vertex of a set in a polyad of a subset of `e₀` lies in the range of `ι`. -/
private lemma polyad_range (hC : Ctx r a part e₀ cls ι τ v) {j : ℕ} (hj : 2 ≤ j) (hjr : j ≤ r)
    {J : Finset (Fin m)} (hJ : J ⊆ e₀) :
    ∀ T ∈ Polyad part j J, ∀ u ∈ T, ∃ y, ι y = u := by
  classical
  rintro T ⟨hTc, hcT, hb⟩ u hu
  unfold below at hb
  obtain ⟨U, hU, hUe⟩ := Finset.mem_image.1 hb
  obtain ⟨hUJ, hUc⟩ := Finset.mem_powersetCard.1 hU
  have hcl := label_clusters_sub hC.fam (j := j - 1) (by omega) (by omega) T U (by omega) hUc hcT
    (hC.crossing_sub (hUJ.trans hJ)) hUe.symm
  obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 (hcl (Finset.mem_image_of_mem _ hu))
  exact hC.range u w (hJ (hUJ hw)) hwu.symm

/-- Pull-back of the polyad of a `j`-subset `J ⊆ e₀`. -/
private lemma polyad_pullback (hC : Ctx r a part e₀ cls ι τ v) {j : ℕ} (hj : 2 ≤ j) (hjr : j ≤ r)
    {J : Finset (Fin m)} (hJ : J ⊆ e₀) (T : Finset (Fin N)) :
    T.image ι ∈ Polyad part j J ↔ T ∈ cplx part cls ι τ (j - 1) ∧ T.image τ ⊆ J := by
  classical
  constructor
  · rintro ⟨hTc, hcT, hb⟩
    rw [hC.card_image_ι] at hTc
    have hcT' := (hC.crossing_iff T).2 hcT
    unfold below at hb
    obtain ⟨U, hU, hUe⟩ := Finset.mem_image.1 hb
    obtain ⟨hUJ, hUc⟩ := Finset.mem_powersetCard.1 hU
    have hUeq := hC.eq_image_τ (j := j - 1) (by omega) (by omega) (by omega) hcT' (hUJ.trans hJ)
      hUc hUe
    subst hUeq
    exact ⟨⟨by omega, hcT', hUe.symm⟩, hUJ⟩
  · rintro ⟨⟨hTc, hcT, hp⟩, hsub⟩
    refine ⟨by rw [hC.card_image_ι]; omega, (hC.crossing_iff T).1 hcT, ?_⟩
    unfold below
    rw [hp]
    exact Finset.mem_image_of_mem _
      (Finset.mem_powersetCard.2 ⟨hsub, by rw [hC.card_image_τ hcT, hTc]⟩)

/-- Pull-back of the part of `P^(j)` containing a `j`-subset `J ⊆ e₀`. -/
private lemma partOf_pullback (hC : Ctx r a part e₀ cls ι τ v) {j : ℕ} (hj : 2 ≤ j)
    (hjr : j + 1 ≤ r) {J : Finset (Fin m)} (hJ : J ⊆ e₀) (hJc : J.card = j) (S : Finset (Fin N)) :
    S.image ι ∈ PartOf part j J ↔ S ∈ cplx part cls ι τ j ∧ S.image τ = J := by
  constructor
  · rintro ⟨hSc, hcS, hp⟩
    rw [hC.card_image_ι] at hSc
    have hcS' := (hC.crossing_iff S).2 hcS
    have hJeq := hC.eq_image_τ (by omega) hjr hSc hcS' hJ hJc hp.symm
    exact ⟨⟨hSc, hcS', by rw [hp, hJeq]⟩, hJeq.symm⟩
  · rintro ⟨⟨hSc, hcS, hp⟩, rfl⟩
    exact ⟨by rw [hC.card_image_ι, hSc], (hC.crossing_iff S).1 hcS, hp⟩

/-- The candidate complex is an `(r, r-1)`-complex. -/
private lemma isComplex (hC : Ctx r a part e₀ cls ι τ v) :
    IsComplex cls (r - 1) (cplx part cls ι τ) := by
  classical
  refine ⟨fun i _ _ S hS => ⟨hS.1, hS.2.1⟩, fun x => ?_, ?_⟩
  · refine ⟨Finset.card_singleton x, ?_, ?_⟩
    · unfold Crossing; rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _
    · simp only [Finset.image_singleton]; exact hC.cl x
  · intro i hi hir S hS T hTS hTc
    obtain ⟨hSc, hcS, hp⟩ := hS
    have hcT : Crossing cls T := Set.InjOn.mono (Finset.coe_subset.2 hTS) hcS
    refine ⟨by omega, hcT, ?_⟩
    have hb := (hC.fam.2 i hi (by omega)).1 (S.image ι) (S.image τ)
      (by rw [hC.card_image_ι, hSc]) (by rw [hC.card_image_τ hcS, hSc])
      ((hC.crossing_iff S).1 hcS) (hC.crossing_sub (hC.image_τ_sub S)) hp
    have hmem : part (i - 1) (T.image ι) ∈ below part i (S.image τ) := by
      rw [← hb]
      unfold below
      exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.2
        ⟨Finset.image_subset_image hTS, by rw [hC.card_image_ι]; omega⟩)
    unfold below at hmem
    obtain ⟨U, hU, hUe⟩ := Finset.mem_image.1 hmem
    obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.1 hU
    have hUeq := hC.eq_image_τ (j := i - 1) (by omega) (by omega) (by omega) hcT
      (hUS.trans (hC.image_τ_sub S)) hUc hUe
    rw [← hUe, hUeq]

/-- Lower levels are `(1/a_j, δ)`-regular, by pulling back the equitability of `P`. -/
private lemma lowerRegular (hC : Ctx r a part e₀ cls ι τ v) {η δ : ℝ}
    (heq : IsEquitable r η δ a part) :
    LowerRegular cls (cplx part cls ι τ) (fun i => 1 / (a i : ℝ)) δ := by
  classical
  intro j hj hjr A hA
  have hJ : A.image v ⊆ e₀ := by
    intro u hu; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hu; exact hC.vmem c
  have hJc : (A.image v).card = j := by rw [Finset.card_image_of_injective _ hC.vinj, hA]
  have h := heq.2.2 j hj hjr (A.image v) hJc (hC.crossing_sub hJ)
  have h' := IsRegular.comap ι hC.inj hC.crossing_iff (by omega)
    (hC.polyad_range hj (by omega) hJ) h
  have e1 : LevelOn cls (cplx part cls ι τ) j A = {S | S.image ι ∈ PartOf part j (A.image v)} := by
    ext S
    show (S ∈ cplx part cls ι τ j ∧ S.image cls = A) ↔ S.image ι ∈ PartOf part j (A.image v)
    rw [hC.partOf_pullback hj hjr hJ hJc, hC.image_τ_eq, (Finset.image_injective hC.vinj).eq_iff]
  have e2 : LevelWithin cls (cplx part cls ι τ) (j - 1) A =
      {T | T.image ι ∈ Polyad part j (A.image v)} := by
    ext T
    show (T ∈ cplx part cls ι τ (j - 1) ∧ T.image cls ⊆ A) ↔ T.image ι ∈ Polyad part j (A.image v)
    rw [hC.polyad_pullback hj (by omega) hJ, hC.image_τ_eq,
      Finset.image_subset_image_iff hC.vinj]
  rw [e1, e2]
  exact h'

/-- Level `r-1` of the candidate complex is the pull-back of the polyad `P̂^(r-1)(e₀)`. -/
private lemma top_eq (hC : Ctx r a part e₀ cls ι τ v) (hr : 2 ≤ r) :
    {T | T.image ι ∈ Polyad part r e₀} = cplx part cls ι τ (r - 1) := by
  ext T
  show T.image ι ∈ Polyad part r e₀ ↔ _
  rw [hC.polyad_pullback hr le_rfl subset_rfl]
  exact and_iff_left (hC.image_τ_sub T)

/-- The preimage of `e₀` is an `r`-clique of level `r-1`. -/
private lemma witness (hC : Ctx r a part e₀ cls ι τ v) (hr : 2 ≤ r) (he₀c : e₀.card = r) :
    ∃ e : Finset (Fin N), e.image ι = e₀ ∧
      e ∈ KClique (Crossing cls) r (cplx part cls ι τ (r - 1)) := by
  classical
  set e := Finset.univ.filter (fun x => ι x ∈ e₀) with he
  have himg : e.image ι = e₀ := by
    ext u
    simp only [he, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hu; obtain ⟨x, rfl⟩ := hC.range u u hu rfl; exact ⟨x, hu, rfl⟩
  refine ⟨e, himg, ?_, (hC.crossing_iff e).2 (himg ▸ hC.cr), ?_⟩
  · rw [← hC.card_image_ι, himg, he₀c]
  · intro T hTe hTc
    rw [← hC.top_eq hr]
    have hTsub : T.image ι ⊆ e₀ := himg ▸ Finset.image_subset_image hTe
    refine ⟨by rw [hC.card_image_ι]; exact hTc, hC.crossing_sub hTsub, ?_⟩
    unfold below
    exact Finset.mem_image_of_mem _
      (Finset.mem_powersetCard.2 ⟨hTsub, by rw [hC.card_image_ι]; omega⟩)

end Ctx

/-! ## Step 2c: the re-indexing of the clusters of `e₀` -/

/-- Re-index the `r` clusters of the crossing `r`-set `e₀` (each of size `s = m / a_1` by
equitability) as `Fin (r * s)`, block `c` going to the cluster of the `c`-th vertex of `e₀`. -/
private lemma exists_ctx {m r : ℕ} (hr : 1 ≤ r) {η δ : ℝ} {a : ℕ → ℕ}
    {part : ℕ → Finset (Fin m) → ℕ} (hfam : IsFamilyOfPartitions r a part)
    (heq : IsEquitable r η δ a part) {e₀ : Finset (Fin m)} (he₀c : e₀.card = r)
    (hcr : Crossing (cluster part) e₀) :
    ∃ (s : ℕ) (cls : Fin (r * s) → Fin r) (ι τ : Fin (r * s) → Fin m) (v : Fin r → Fin m),
      a 1 * s = m ∧ ClassesOfSize cls s ∧ Ctx r a part e₀ cls ι τ v := by
  classical
  set v : Fin r → Fin m := fun c => e₀.orderEmbOfFin he₀c c with hv
  have hvinj : Function.Injective v := (e₀.orderEmbOfFin he₀c).injective
  have hvmem : ∀ c, v c ∈ e₀ := fun c => Finset.orderEmbOfFin_mem e₀ he₀c c
  have ha : 0 < a 1 := lt_of_le_of_lt (Nat.zero_le _) (hfam.1 (v ⟨0, hr⟩))
  set F : Fin r → Finset (Fin m) :=
    fun c => Finset.univ.filter (fun u => cluster part u = cluster part (v c)) with hF
  have hFm : ∀ c, a 1 * (F c).card = m := by
    intro c
    have h := heq.1 (cluster part (v c)) (hfam.1 _)
    have hset : {u : Fin m | cluster part u = cluster part (v c)} = ↑(F c) := by
      ext u; simp [hF]
    rwa [hset, Set.ncard_coe_finset] at h
  have hFc : ∀ c, (F c).card = m / a 1 := fun c =>
    (Nat.div_eq_of_eq_mul_left ha (by rw [mul_comm]; exact (hFm c).symm)).symm
  set emb : Fin r → Fin (m / a 1) → Fin m := fun c i => (F c).orderEmbOfFin (hFc c) i with hemb
  have hembF : ∀ c i, cluster part (emb c i) = cluster part (v c) := by
    intro c i
    have := Finset.orderEmbOfFin_mem (F c) (hFc c) i
    exact (Finset.mem_filter.1 this).2
  have hembinj : ∀ c, Function.Injective (emb c) := fun c => ((F c).orderEmbOfFin (hFc c)).injective
  set ι : Fin (r * (m / a 1)) → Fin m :=
    fun x => emb (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 with hι
  set cls : Fin (r * (m / a 1)) → Fin r := fun x => (finProdFinEquiv.symm x).1 with hcls
  refine ⟨m / a 1, cls, ι, fun x => v (cls x), v, by rw [← hFc ⟨0, hr⟩]; exact hFm _, ?_, ?_⟩
  · intro c
    have hset : {x : Fin (r * (m / a 1)) | cls x = c} =
        Set.range (fun i : Fin (m / a 1) => finProdFinEquiv (c, i)) := by
      ext x
      simp only [Set.mem_range, hcls]
      constructor
      · intro hx
        refine ⟨(finProdFinEquiv.symm x).2, ?_⟩
        rw [← hx]; exact finProdFinEquiv.apply_symm_apply x
      · rintro ⟨i, rfl⟩
        show (finProdFinEquiv.symm (finProdFinEquiv (c, i))).1 = c
        rw [Equiv.symm_apply_apply]
    show {x : Fin (r * (m / a 1)) | cls x = c}.ncard = m / a 1
    rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro i j hij
    have := congrArg (fun x => (finProdFinEquiv.symm x).2) hij
    simpa using this
  · refine ⟨hfam, hcr, ?_, hvinj, hvmem, fun _ => rfl, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨c', i'⟩, rfl⟩ := finProdFinEquiv.surjective y
      simp only [hι, Equiv.symm_apply_apply] at hxy
      have h1 : cluster part (v c) = cluster part (v c') := by
        rw [← hembF c i, ← hembF c' i', hxy]
      have hcc : c = c' := hvinj (hcr (hvmem c) (hvmem c') h1)
      subst hcc
      rw [hembinj c hxy]
    · intro x; exact hembF _ _
    · intro u w hw huw
      obtain ⟨c, rfl⟩ : w ∈ Set.range v := by
        have : w ∈ Set.range (e₀.orderEmbOfFin he₀c) := by
          rw [Finset.range_orderEmbOfFin]; exact hw
        obtain ⟨c, hc⟩ := this
        exact ⟨c, hc⟩
      have huF : u ∈ F c := by simp [hF, huw]
      have : u ∈ Set.range ((F c).orderEmbOfFin (hFc c)) := by
        rw [Finset.range_orderEmbOfFin]; exact huF
      obtain ⟨i, hi⟩ := this
      refine ⟨finProdFinEquiv (c, i), ?_⟩
      simp only [hι, Equiv.symm_apply_apply, hemb]
      exact hi

/-! ## Step 2c: the regular complex on the clusters of `e₀` -/

/-- **Complex construction.**  The clusters `W_1, …, W_r` of `e₀` (size `s = m / a_1`), re-indexed
as `Fin (r * s)` through an injection `ι`, carry the complex `G_1` = singletons,
`G_j` = pull-back of the parts of `P^(j)` containing the `j`-subsets of `e₀` (`2 ≤ j ≤ r-1`),
whose lower levels are `(1/a_j, δ)`-regular (from equitability) and whose level `r-1`
pulls back the polyad `P̂^(r-1)(e₀)`.  The top-level regularity of `X₀` transports by
`IsRegular.comap`. -/
lemma build_complex {m r : ℕ} (hr : 3 ≤ r) (η δ δk d₀ : ℝ) (a : ℕ → ℕ) (ra : ℕ)
    (part : ℕ → Finset (Fin m) → ℕ) (hfam : IsFamilyOfPartitions r a part)
    (heq : IsEquitable r η δ a part) (X₀ : Finset (Finset (Fin m))) (e₀ : Finset (Fin m))
    (he₀ : e₀ ∈ X₀) (he₀c : e₀.card = r) (hcr : Crossing (cluster part) e₀)
    (hreg : IsRegular (Crossing (cluster part)) r {S | S ∈ X₀} (Polyad part r e₀) d₀ δk ra) :
    ∃ (s : ℕ) (cls : Fin (r * s) → Fin r) (G : ℕ → Set (Finset (Fin (r * s))))
      (ι : Fin (r * s) → Fin m),
      a 1 * s = m ∧ Function.Injective ι ∧ ClassesOfSize cls s ∧ IsComplex cls (r - 1) G ∧
      LowerRegular cls G (fun i => 1 / (a i : ℝ)) δ ∧
      IsRegular (Crossing cls) r {S | S.image ι ∈ X₀} (G (r - 1)) d₀ δk ra ∧
      ∃ e : Finset (Fin (r * s)), e.image ι = e₀ ∧ e ∈ KClique (Crossing cls) r (G (r - 1)) := by
  obtain ⟨s, cls, ι, τ, v, hs, hcls, hC⟩ := exists_ctx (by omega) hfam heq he₀c hcr
  have htop := IsRegular.comap ι hC.inj hC.crossing_iff (by omega)
    (hC.polyad_range (by omega) le_rfl subset_rfl) hreg
  rw [hC.top_eq (by omega)] at htop
  exact ⟨s, cls, cplx part cls ι τ, ι, hs, hC.inj, hcls, hC.isComplex, hC.lowerRegular heq,
    htop, hC.witness (by omega) he₀c⟩

end CubicSize
