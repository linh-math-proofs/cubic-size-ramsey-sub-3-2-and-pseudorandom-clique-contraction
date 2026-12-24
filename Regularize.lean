module

public import RegPolyad
public import RegComplex

@[expose] public section

/-! # Regularize: regularity cleaning and extraction of a regular complex (Theorem 3.2, Step 2)

Theorem 3.2, Step 2 of the source proof.  Apply the Rödl–Schacht regularity lemma
(`RodlSchachtRegularity`) to the dense `r`-graph `X` restricted to `m = T₀!⌊N/T₀!⌋` vertices;
delete edges meeting the leftover vertices, non-transversal edges, edges in irregular polyads and
edges in polyads of relative density `< α/4`; pick a surviving cluster-transversal edge
`e₀ = {v₁, …, v_r}` in clusters `W₁, …, W_r` of size `s ≥ N/(2T₀)`; let `G_j[W_S]` be the part of
`P^(j)` containing `{v_u : u ∈ S}` (`2 ≤ j ≤ r-1`); the polyad `P̂₀ = P̂^(r-1)(e₀)` has
`|K_r(P̂₀)| ≥ (2/3) s^r ∏ d_i^{C(r,i)}` (`KRSDenseCountingExtension`, part (i)); finally slice
`X ∩ K_r(P̂₀)` to density exactly `d_r` (`Slice.slice`).  The complex is re-indexed on
`Fin (r * s)` (class `c` = the `c`-th block of `s` vertices) through the injection `ι`.

Lower densities are `d_i = 1/a_i` with `a_i ≤ T₀`, so `1/T₀ ≤ d_i ≤ 1`; the arbitrary choice
functions `δf, rf, sf` (supplied by Proposition 3.1) are honoured since only finitely many
density vectors occur.
-/

namespace CubicSize

/-! ## Monotonicity of regularity

Regularity `(d, δ, r)` is stronger for smaller `δ` and for larger `r`; a density above `1`
may be capped at `1`.  These are used to feed the regularity lemma the finitely many
parameter choices `δ(a) = min(1, δf(d(a)), δ_DCL(a))` and `r(a) = rf(d(a))`. -/

/-- Shrinking `δ` strengthens `(d, δ, r)`-regularity. -/
private lemma IsRegular.mono_delta {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ δ' : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ' r)
    (hδ : δ' ≤ δ) : IsRegular cr j G P d δ r := by
  intro Q hQ hK
  have hU : (0 : ℝ) ≤ ((⋃ i, KClique cr j (Q i)).ncard : ℝ) := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ ((KClique cr j P).ncard : ℝ) := Nat.cast_nonneg _
  have h1 := h Q hQ (le_trans (mul_le_mul_of_nonneg_right hδ hP) hK)
  exact h1.trans (mul_le_mul_of_nonneg_right hδ hU)

/-- Testing more subgraphs at once (larger `r`) strengthens regularity. -/
private lemma IsRegular.mono_r {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r r' : ℕ} (h : IsRegular cr j G P d δ r')
    (hr : r ≤ r') : IsRegular cr j G P d δ r := by
  intro Q hQ hK
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  set Q' : Fin r' → Set (Finset (Fin N)) :=
    fun i => if hi : i.val < r then Q ⟨i, hi⟩ else Q ⟨0, hr0⟩ with hQ'
  have hU : (⋃ i, KClique cr j (Q' i)) = ⋃ i, KClique cr j (Q i) := by
    ext S
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h' : i.val < r
      · exact ⟨⟨i, h'⟩, by simpa [hQ', h'] using hi⟩
      · exact ⟨⟨0, hr0⟩, by simpa [hQ', h'] using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨⟨i, lt_of_lt_of_le i.2 hr⟩, ?_⟩
      simpa [hQ', i.2] using hi
  have hQ'P : ∀ i, Q' i ⊆ P := by
    intro i
    by_cases h' : i.val < r
    · simpa [hQ', h'] using hQ ⟨i, h'⟩
    · simpa [hQ', h'] using hQ ⟨0, hr0⟩
  have := h Q' hQ'P (by rw [hU]; exact hK)
  rwa [hU] at this

/-- A density `d ≥ 1` can be capped at `1`. -/
private lemma IsRegular.cap_one {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r)
    (hd : 1 ≤ d) : IsRegular cr j G P 1 δ r := by
  intro Q hQ hK
  have h1 := h Q hQ hK
  set U := ⋃ i, KClique cr j (Q i)
  have hc : ((G ∩ U).ncard : ℝ) ≤ (U.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hU : (0 : ℝ) ≤ (U.ncard : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at h1 ⊢
  constructor
  · nlinarith [h1.1]
  · nlinarith [h1.2]

/-- Regularity with a density `d ≥ 0` yields regularity with the density `min d 1 ∈ [0, 1]`. -/
private lemma IsRegular.min_one {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r) :
    IsRegular cr j G P (min d 1) δ r := by
  rcases le_total d 1 with hd | hd
  · rwa [min_eq_left hd]
  · rw [min_eq_right hd]; exact h.cap_one hd

/-- Regularity w.r.t. `P` survives intersecting `G` with `K_j(P)`. -/
private lemma IsRegular.inter_kclique {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r) :
    IsRegular cr j (G ∩ KClique cr j P) P d δ r := by
  intro Q hQ hK
  have hsub : (⋃ i, KClique cr j (Q i)) ⊆ KClique cr j P := by
    intro S hS
    simp only [Set.mem_iUnion] at hS
    obtain ⟨i, hS⟩ := hS
    exact ⟨hS.1, hS.2.1, fun T hT hc => hQ i (hS.2.2 T hT hc)⟩
  have : G ∩ KClique cr j P ∩ ⋃ i, KClique cr j (Q i) = G ∩ ⋃ i, KClique cr j (Q i) := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
  rw [this]; exact h Q hQ hK

/-- A `(d, δ, r)`-regular `G` with `δ < d`, `δ ≤ 1`, `r ≥ 1` and `K_j(P) ≠ ∅` is nonempty
(test with `Q_i = P`). -/
private lemma IsRegular.nonempty_of {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r)
    (hr : 1 ≤ r) (hδ1 : δ ≤ 1) (hdδ : δ < d) (hK : 0 < (KClique cr j P).ncard) :
    G.Nonempty := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hU : (⋃ _i : Fin r, KClique cr j P) = KClique cr j P := Set.iUnion_const _
  have hK' : (0 : ℝ) < ((KClique cr j P).ncard : ℝ) := by exact_mod_cast hK
  have h1 := h (fun _ => P) (fun _ => le_rfl) (by
    rw [hU]; nlinarith)
  rw [hU] at h1
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg] at h1
  have hd0 : 0 < d := lt_of_le_of_lt (by nlinarith [abs_nonneg (d * ((KClique cr j P).ncard : ℝ))]) hdδ
  rw [abs_of_pos (by positivity)] at h1
  nlinarith

/-- `LowerRegular` is stronger for smaller `δ`. -/
private lemma LowerRegular.mono_delta {N k : ℕ} {cls : Fin N → Fin k}
    {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ} {δ δ' : ℝ} (h : LowerRegular cls G d δ')
    (hδ : δ' ≤ δ) : LowerRegular cls G d δ :=
  fun j hj hj' A hA => (h j hj hj' A hA).mono_delta hδ

/-- `LowerRegular` only depends on `d_j` for `2 ≤ j ≤ k-1`. -/
private lemma LowerRegular.congr_d {N k : ℕ} {cls : Fin N → Fin k}
    {G : ℕ → Set (Finset (Fin N))} {d d' : ℕ → ℝ} {δ : ℝ} (h : LowerRegular cls G d δ)
    (hd : ∀ j, 2 ≤ j → j + 1 ≤ k → d j = d' j) : LowerRegular cls G d' δ := by
  intro j hj hj' A hA
  rw [← hd j hj hj']; exact h j hj hj' A hA

/-- Level `i` of a complex on `M` vertices has at most `M^i` edges. -/
private lemma level_ncard_le {M k : ℕ} {cls : Fin M → Fin k} {top : ℕ}
    {G : ℕ → Set (Finset (Fin M))} (hcx : IsComplex cls top G) (i : ℕ) (hi : 1 ≤ i)
    (hit : i ≤ top) : ((G i).ncard : ℝ) ≤ (M : ℝ) ^ i := by
  classical
  have hsub : G i ⊆ ↑((Finset.univ : Finset (Fin M)).powersetCard i) := by
    intro S hS; simp [Finset.mem_powersetCard, (hcx.1 i hi hit S hS).1]
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
  calc ((G i).ncard : ℝ) ≤ (M.choose i : ℝ) := by exact_mod_cast this
    _ ≤ (M : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow M i

/-! ## The density vector and the KRS lower bound for `|K_r(G_{r-1})|` -/

/-- The density vector `d(a)`: `d_i = 1/a_i` below the top level and `d_r = d_r`. -/
noncomputable def regDvec (r : ℕ) (dr : ℝ) (a : ℕ → ℕ) : ℕ → ℝ :=
  fun i => if i = r then dr else 1 / (a i : ℝ)

/-- The complete `(r, r-1)`-complex on `Fin r` (classes = identity): level `i` is all
`i`-subsets. -/
private def fullCx (r : ℕ) : ℕ → Set (Finset (Fin r)) := fun i => {e | e.card = i}

private lemma fullCx_isComplex (r : ℕ) : IsComplex (fun x : Fin r => x) (r - 1) (fullCx r) := by
  refine ⟨fun i _ _ S hS => ⟨hS, fun x _ y _ h => h⟩, fun v => by simp [fullCx],
    fun i _ _ S _ T _ hc => ?_⟩
  show T.card = i - 1
  omega

private lemma fullCx_ncard (r i : ℕ) : (fullCx r i).ncard = r.choose i := by
  classical
  have : fullCx r i = ↑((Finset.univ : Finset (Fin r)).powersetCard i) := by
    ext e; simp [fullCx, Finset.mem_powersetCard]
  rw [this, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Copies of the complete complex on `Fin r` inject into `K_r(G_{r-1})` (via their images). -/
private lemma copies_le_kclique {r s : ℕ} (hr : 3 ≤ r) (cls : Fin (r * s) → Fin r)
    (G : ℕ → Set (Finset (Fin (r * s)))) :
    (Copies (r - 1) cls G (fun x : Fin r => x) (fullCx r) Finset.univ).ncard ≤
      (KClique (Crossing cls) r (G (r - 1))).ncard := by
  classical
  refine Set.ncard_le_ncard_of_injOn (fun f => (Finset.univ : Finset {x // x ∈ Finset.univ}).image f)
    ?_ ?_ (Set.toFinite _)
  · rintro f ⟨hinj, hcl, hed⟩
    have hcard : ((Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin r))}).image f).card
        = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
        Finset.card_univ, Fintype.card_fin]
    refine ⟨hcard, ?_, fun T hT hc => ?_⟩
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy₁ hy₂
      obtain ⟨x₁, rfl⟩ := hy₁
      obtain ⟨x₂, rfl⟩ := hy₂
      rw [hcl, hcl] at h
      rw [Subtype.ext h]
    · let g : Fin r → Fin (r * s) := fun x => f ⟨x, Finset.mem_univ x⟩
      have hg : Function.Injective g := fun a b h => by
        have := hinj h; simpa using this
      let e : Finset (Fin r) := Finset.univ.filter fun x => g x ∈ T
      have heT : e.image g = T := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have := hT hy
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
          obtain ⟨x, rfl⟩ := this
          exact ⟨x.1, hy, rfl⟩
      have hime : imageOn Finset.univ f e = e.image g := by
        ext y
        simp only [imageOn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, g]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, Finset.mem_univ x⟩, hx, rfl⟩
      have hec : e.card = r - 1 := by
        rw [← Finset.card_image_of_injective e hg, heT]; omega
      have := hed (r - 1) (by omega) le_rfl e hec (Finset.subset_univ _)
      rwa [hime, heT] at this
  · rintro f₁ ⟨-, hcl₁, -⟩ f₂ ⟨-, hcl₂, -⟩ h
    funext x
    have hx : f₁ x ∈ (Finset.univ : Finset {x // x ∈ (Finset.univ : Finset (Fin r))}).image f₂ := by
      simp only at h; rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx
    have : y = x := Subtype.ext (by have h1 := hcl₂ y; have h2 := hcl₁ x; rw [hy] at h1; exact h1.symm.trans h2)
    rw [← hy, this]

/-- **Dense counting lower bound** (KRS part (i) with `β = 1/3`, `H` = complete
`(r, r-1)`-complex): `|K_r(G_{r-1})| ≥ (2/3) s^r ∏_{i=2}^{r-1} d_i^{C(r,i)}`. -/
private lemma krs_lower (hDense : KRSDenseCountingExtension) (r : ℕ) (hr : 3 ≤ r)
    (d : ℕ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n₀ : ℕ, (∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i) →
      ∀ s : ℕ, n₀ ≤ s → ∀ (cls : Fin (r * s) → Fin r) (G : ℕ → Set (Finset (Fin (r * s)))),
        ClassesOfSize cls s → IsComplex cls (r - 1) G → LowerRegular cls G d δ →
        (2 / 3 : ℝ) * (s : ℝ) ^ r * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ (r.choose i) ≤
          ((KClique (Crossing cls) r (G (r - 1))).ncard : ℝ) := by
  by_cases hd : ∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i
  swap
  · exact ⟨1, one_pos, le_rfl, 0, fun h => absurd h hd⟩
  obtain ⟨δ, hδ, n₀, H⟩ := hDense r hr r (by omega) (1 / 3) (by norm_num) d hd
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, n₀, fun _ s hs cls G hcls hcx hlow => ?_⟩
  have h1 := (H s hs (r * s) cls G hcls hcx (hlow.mono_delta (min_le_left _ _)) r
    (fun x : Fin r => x) (fullCx r) le_rfl (fullCx_isComplex r)).1
  simp only [fullCx_ncard] at h1
  have h2 := copies_le_kclique hr cls G
  have h2' : ((Copies (r - 1) cls G (fun x : Fin r => x) (fullCx r) Finset.univ).ncard : ℝ) ≤
      ((KClique (Crossing cls) r (G (r - 1))).ncard : ℝ) := by exact_mod_cast h2
  rw [abs_le] at h1
  nlinarith [h1.1]

/-! ## Arithmetic for the choice of `M₀` -/

/-- For `s` large, the union-bound condition of `slice` holds. -/
private lemma eventually_big (r : ℕ) (hr : 1 ≤ r) (rr : ℕ) (δ c : ℝ) (hδ : 0 < δ) :
    ∃ S : ℕ, 0 < c → ∀ s : ℕ, S ≤ s → ∀ P K : ℝ, 0 ≤ P → P ≤ ((r * s : ℕ) : ℝ) ^ (r - 1) →
      c * (s : ℝ) ^ r ≤ K → ((rr : ℝ) * P + 1) * Real.log 2 < δ ^ 3 * K / 2 := by
  set A : ℝ := (rr : ℝ) * (r : ℝ) ^ (r - 1) + 1
  refine ⟨⌈2 * A / (δ ^ 3 * c)⌉₊ + 1, fun hc s hs P K hP0 hP hK => ?_⟩
  have hA : 0 < A := by positivity
  have hδc : 0 < δ ^ 3 * c := by positivity
  have hs' : 2 * A / (δ ^ 3 * c) < s := by
    have := Nat.le_ceil (2 * A / (δ ^ 3 * c))
    have : ((⌈2 * A / (δ ^ 3 * c)⌉₊ + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
    push_cast at this; linarith
  have hs1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ s := le_trans (Nat.le_add_left 1 _) hs
    exact_mod_cast this
  have hpow : (1 : ℝ) ≤ (s : ℝ) ^ (r - 1) := one_le_pow₀ hs1
  have hsr : (s : ℝ) ^ r = s * (s : ℝ) ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hP' : P ≤ (r : ℝ) ^ (r - 1) * (s : ℝ) ^ (r - 1) := by
    rw [← mul_pow]; push_cast at hP; exact hP
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : ((rr : ℝ) * P + 1) * Real.log 2 < A * (s : ℝ) ^ (r - 1) := by
    have h1 : (rr : ℝ) * P + 1 ≤ A * (s : ℝ) ^ (r - 1) := by
      have : (rr : ℝ) * P ≤ (rr : ℝ) * ((r : ℝ) ^ (r - 1) * (s : ℝ) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_left hP' (Nat.cast_nonneg _)
      simp only [A]; nlinarith
    have h0 : 0 < (rr : ℝ) * P + 1 := by positivity
    nlinarith
  have hR : A * (s : ℝ) ^ (r - 1) < δ ^ 3 * K / 2 := by
    have h1 : 2 * A < δ ^ 3 * c * s := by
      rw [div_lt_iff₀ hδc] at hs'; linarith
    have h2 : δ ^ 3 * (c * (s : ℝ) ^ r) ≤ δ ^ 3 * K :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    rw [hsr] at h2
    have h3 : 2 * A * (s : ℝ) ^ (r - 1) < δ ^ 3 * c * s * (s : ℝ) ^ (r - 1) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    nlinarith
  linarith

/-- Restricting to the prefix loses at most `(α/4) C(N, r)` edges once `N ≥ 4 r K / α`, so
the restricted graph keeps more than `(3α/4) C(m, r)` edges. -/
private lemma prefix_count {N m r K : ℕ} (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) (hmN : m ≤ N)
    (hNm : N - m ≤ K) (hN : 4 * r * K / α ≤ N) (x y : ℝ) (hx : α * (N.choose r : ℝ) < x)
    (hy : x - ((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ) ≤ y) :
    3 * α / 4 * (m.choose r : ℝ) < y := by
  have hmc : (m.choose r : ℝ) ≤ (N.choose r : ℝ) := by exact_mod_cast Nat.choose_le_choose r hmN
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hy hx ⊢
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hx ⊢
    simp at hx ⊢; linarith
  have hid : N * (N - 1).choose (r - 1) = N.choose r * r := by
    have := Nat.add_one_mul_choose_eq (N - 1) (r - 1)
    rwa [Nat.sub_add_cancel hN0, Nat.sub_add_cancel hr] at this
  have hid' : (N : ℝ) * ((N - 1).choose (r - 1) : ℝ) = (N.choose r : ℝ) * r := by
    exact_mod_cast hid
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hloss : ((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ) ≤ α / 4 * (N.choose r : ℝ) := by
    have hK : ((N - m : ℕ) : ℝ) ≤ K := by exact_mod_cast hNm
    have h4 : 4 * r * (K : ℝ) ≤ α * N := by rw [div_le_iff₀ hα] at hN; linarith
    have hc0 : (0 : ℝ) ≤ ((N - 1).choose (r - 1) : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ (N.choose r : ℝ) := Nat.cast_nonneg _
    have : (N : ℝ) * (((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ)) ≤
        (N : ℝ) * (α / 4 * (N.choose r : ℝ)) := by
      calc (N : ℝ) * (((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ))
          = ((N - m : ℕ) : ℝ) * ((N.choose r : ℝ) * r) := by rw [← hid']; ring
        _ ≤ (K : ℝ) * ((N.choose r : ℝ) * r) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = (4 * r * (K : ℝ)) * (N.choose r : ℝ) / 4 := by ring
        _ ≤ (α * N) * (N.choose r : ℝ) / 4 := by gcongr
        _ = (N : ℝ) * (α / 4 * (N.choose r : ℝ)) := by ring
    exact le_of_mul_le_mul_left this hNr
  nlinarith

/-- **Regularity cleaning** (Theorem 3.2, Step 2). -/
theorem regularize (hReg : RodlSchachtRegularity) (hDense : KRSDenseCountingExtension)
    (r : ℕ) (hr : 3 ≤ r) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (dr : ℝ) (hdr : 0 < dr)
    (hdr' : dr ≤ α / 8) (δr : ℝ) (hδr : 0 < δr) (hδr' : δr ≤ dr / 2)
    (δf : (ℕ → ℝ) → ℝ) (rf : (ℕ → ℝ) → ℕ) (sf : (ℕ → ℝ) → ℕ) (hδf : ∀ d, 0 < δf d)
    (hrf : ∀ d, 1 ≤ rf d) :
    ∃ T₀ M₀ : ℕ, 1 ≤ T₀ ∧ ∀ N : ℕ, M₀ ≤ N → ∀ X : Finset (Finset (Fin N)), IsUnif r X →
      α * (N.choose r : ℝ) < X.card →
      ∃ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ r → 1 / (T₀ : ℝ) ≤ d i ∧ d i ≤ 1) ∧ d r = dr ∧
      ∃ (s : ℕ) (cls : Fin (r * s) → Fin r) (G : ℕ → Set (Finset (Fin (r * s))))
        (ι : Fin (r * s) → Fin N),
        sf d ≤ s ∧ N ≤ 2 * T₀ * s ∧ Function.Injective ι ∧ ClassesOfSize cls s ∧
        IsRegularComplex cls G d δr (δf d) (rf d) ∧ (G r).Nonempty ∧
        ∀ e ∈ G r, e.image ι ∈ X := by
  classical
  have hr1 : 1 ≤ r := by omega
  -- parameters `δ_k`, `δ(a)`, `r(a)`
  set δk : ℝ := min (δr / 2) (α / (16 * r.factorial)) with hδk_def
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hδk0 : 0 < δk := lt_min (by linarith) (by positivity)
  have hδk1 : δk ≤ α / (16 * r.factorial) := min_le_right _ _
  have hδk2 : 2 * δk ≤ δr := by
    have := min_le_left (δr / 2) (α / (16 * r.factorial)); linarith
  choose δD hδD0 hδD1 n₀D hD using krs_lower hDense r hr
  let dd : (ℕ → ℕ) → ℕ → ℝ := fun a => regDvec r dr a
  let δa : (ℕ → ℕ) → ℝ := fun a => min (δf (dd a)) (δD (dd a))
  let ra : (ℕ → ℕ) → ℕ := fun a => rf (dd a)
  have hδa : ∀ a, 0 < δa a ∧ δa a ≤ 1 := fun a =>
    ⟨lt_min (hδf _) (hδD0 _), (min_le_right _ _).trans (hδD1 _)⟩
  let cA : (ℕ → ℕ) → ℝ := fun a =>
    (2 / 3 : ℝ) * ∏ i ∈ Finset.Icc 2 (r - 1), dd a i ^ (r.choose i)
  choose SB hSB using fun a => eventually_big r hr1 (ra a) δr (cA a) hδr
  obtain ⟨T₀, n₀, hT⟩ := hReg r (by omega) (α / 8) δk (by positivity) hδk0 ra δa
    (fun a => hrf _) hδa
  -- the finitely many admissible `a ∈ [T₀]^{r-1}`
  let enc : (Fin r → Fin (T₀ + 1)) → ℕ → ℕ := fun f j =>
    if h : j < r then ((f ⟨j, h⟩ : Fin (T₀ + 1)) : ℕ) else 0
  let B : (ℕ → ℕ) → ℕ := fun a => max 1 (max (sf (dd a)) (max (n₀D (dd a)) (SB a)))
  let Bmax : ℕ := Finset.univ.sup fun f => B (enc f)
  have hBmax : ∀ a : ℕ → ℕ, (∀ j, (1 ≤ j ∧ j + 1 ≤ r → 1 ≤ a j ∧ a j ≤ T₀) ∧
      (¬ (1 ≤ j ∧ j + 1 ≤ r) → a j = 0)) → B a ≤ Bmax := by
    intro a ha
    let f : Fin r → Fin (T₀ + 1) := fun j => ⟨a j, by
      by_cases h : 1 ≤ j.val ∧ j.val + 1 ≤ r
      · have := (ha j).1 h; omega
      · have := (ha j).2 h; omega⟩
    have hef : enc f = a := by
      funext j
      simp only [enc, f]
      split_ifs with h
      · rfl
      · exact ((ha j).2 (by omega)).symm
    calc B a = B (enc f) := by rw [hef]
      _ ≤ Bmax := Finset.le_sup (f := fun f => B (enc f)) (Finset.mem_univ f)
  set K := T₀.factorial with hK_def
  have hKpos : 0 < K := Nat.factorial_pos _
  refine ⟨max T₀ 1, 2 * K + n₀ + 2 * r ^ 2 + T₀ * Bmax + ⌈4 * r * K / α⌉₊, le_max_right _ _, ?_⟩
  intro N hN X hX hXd
  set m := K * (N / K) with hm_def
  have hmN : m ≤ N := Nat.mul_div_le N K
  have hNm : N - m < K := by
    have := Nat.mod_lt N hKpos; have := Nat.div_add_mod N K; omega
  have hceil : 4 * r * (K : ℝ) / α ≤ N := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈4 * r * (K : ℝ) / α⌉₊ ≤ N by omega)
  -- Step 2a: restriction to the prefix
  obtain ⟨X₀, hX₀, hX₀X, hX₀c⟩ := restrict_prefix hmN X hX
  have hdense := prefix_count hr1 α hα hmN hNm.le hceil _ _ hXd hX₀c
  -- the regularity lemma on `m` vertices
  obtain ⟨a, ha, part, hfam, heq, hrw⟩ := hT m (by omega) (Dvd.intro _ rfl) {S | S ∈ X₀}
    (fun S hS => hX₀ S hS)
  -- Step 2b: cleaning
  obtain ⟨e₀, he₀, hcr, d₀, hd₀l, hd₀u, hreg0⟩ := exists_dense_regular_polyad hr α δk hα
    hδk1 (by omega) a (ra a) part hfam heq.2.1 X₀ hX₀ hrw hdense
  -- Step 2c: the complex
  obtain ⟨s, cls, G, ι, has, hι, hcls, hcx, hlow, htop, -, -, -⟩ :=
    build_complex hr (α / 8) (δa a) δk d₀ a (ra a) part hfam heq X₀ e₀ he₀ (hX₀ e₀ he₀) hcr
      hreg0
  have ha1 := (ha 1).1 ⟨le_rfl, by omega⟩
  have hT1 : 1 ≤ T₀ := ha1.1.trans ha1.2
  have hmT : m ≤ T₀ * s := has ▸ Nat.mul_le_mul_right s ha1.2
  have hs : Bmax ≤ s := by
    have h1 : T₀ * Bmax ≤ m := by omega
    exact Nat.le_of_mul_le_mul_left (h1.trans hmT) (by omega)
  have hBa := (hBmax a ha).trans hs
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hBa
  have hsf : sf (dd a) ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hBa
  have hsn : n₀D (dd a) ≤ s :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBa
  have hsS : SB a ≤ s :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hBa
  have hdeq : ∀ j, 2 ≤ j → j + 1 ≤ r → (1 / (a j : ℝ)) = dd a j := by
    intro j _ _; simp [dd, regDvec, show j ≠ r by omega]
  have hdpos : ∀ i, 2 ≤ i → i + 1 ≤ r → 0 < dd a i := by
    intro i h1 h2
    rw [← hdeq i h1 h2]
    have := (ha i).1 ⟨by omega, h2⟩
    have : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast (show 0 < a i by omega)
    positivity
  have hlowD : LowerRegular cls G (dd a) (δD (dd a)) :=
    (hlow.congr_d hdeq).mono_delta (min_le_right _ _)
  have hKr := hD (dd a) hdpos s hsn cls G hcls hcx hlowD
  have hcpos : 0 < cA a := by
    have : 0 < ∏ i ∈ Finset.Icc 2 (r - 1), dd a i ^ (r.choose i) :=
      Finset.prod_pos fun i hi => by
        rw [Finset.mem_Icc] at hi; exact pow_pos (hdpos i hi.1 (by omega)) _
    simp only [cA]; positivity
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hKr' : cA a * (s : ℝ) ^ r ≤ ((KClique (Crossing cls) r (G (r - 1))).ncard : ℝ) := by
    simp only [cA]; linarith [hKr]
  have hKpos' : 0 < (KClique (Crossing cls) r (G (r - 1))).ncard := by
    have : (0 : ℝ) < cA a * (s : ℝ) ^ r := by positivity
    exact_mod_cast this.trans_le hKr'
  have hPcard := level_ncard_le hcx (r - 1) (by omega) le_rfl
  have hbig := hSB a hcpos s hsS _ _ (Nat.cast_nonneg _) hPcard hKr'
  have hdr0 : dr ≤ d₀ := by linarith
  -- Step 2d: slicing
  obtain ⟨X', hX'sub, hX'reg⟩ := slice (Crossing cls) r (G (r - 1))
    ({S | S.image ι ∈ X₀} ∩ KClique (Crossing cls) r (G (r - 1))) d₀ dr δk δr (ra a)
    Set.inter_subset_right htop.inter_kclique hdr hdr0 hd₀u hδk0.le hδk2 hbig
  have hddr : dd a r = dr := by simp [dd, regDvec]
  refine ⟨dd a, ?_, hddr, s, cls, fun i => if i = r then X' else G i, Fin.castLE hmN ∘ ι, hsf,
    ?_, (Fin.castLE_injective hmN).comp hι, hcls, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i h1 h2
    rw [← hdeq i h1 h2]
    have hai := (ha i).1 ⟨by omega, h2⟩
    have hai0 : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast (show 0 < a i by omega)
    refine ⟨one_div_le_one_div_of_le hai0 ?_, ?_⟩
    · exact_mod_cast hai.2.trans (le_max_left _ _)
    · rw [div_le_one hai0]; exact_mod_cast hai.1
  · have hm' : m ≤ max T₀ 1 * s := hmT.trans (Nat.mul_le_mul_right s (le_max_left _ _))
    have : N ≤ 2 * m := by omega
    calc N ≤ 2 * (max T₀ 1 * s) := by omega
      _ = 2 * max T₀ 1 * s := by ring
  · -- `G'` is an `(r, r)`-complex
    refine ⟨fun i hi hi' S hS => ?_, fun v => ?_, fun i hi hi' S hS T hT hc => ?_⟩
    · by_cases h : i = r
      · have hS' : S ∈ X' := by simpa [h] using hS
        have := (hX'sub hS').2
        exact ⟨h ▸ this.1, this.2.1⟩
      · have hS' : S ∈ G i := by simpa [h] using hS
        exact hcx.1 i hi (by omega) S hS'
    · show {v} ∈ (if 1 = r then X' else G 1)
      rw [if_neg (by omega)]; exact hcx.2.1 v
    · show T ∈ (if i - 1 = r then X' else G (i - 1))
      rw [if_neg (by omega)]
      by_cases h : i = r
      · have hS' : S ∈ X' := by simpa [h] using hS
        have := (hX'sub hS').2.2.2 T hT (by omega)
        rwa [h]
      · have hS' : S ∈ G i := by simpa [h] using hS
        exact hcx.2.2 i hi (by omega) S hS' T hT hc
  · intro j hj hj' A hA
    simp only [LevelOn, LevelWithin, if_neg (show j ≠ r by omega),
      if_neg (show j - 1 ≠ r by omega)]
    rw [← hdeq j hj hj']
    exact (hlow j hj hj' A hA).mono_delta (min_le_left _ _)
  · show IsRegular (Crossing cls) r (if r = r then X' else G r)
      (if r - 1 = r then X' else G (r - 1)) (dd a r) δr (rf (dd a))
    rw [if_pos rfl, if_neg (by omega), hddr]
    exact hX'reg
  · show (if r = r then X' else G r).Nonempty
    rw [if_pos rfl]
    exact hX'reg.nonempty_of (hrf _) (by linarith) (by linarith) hKpos'
  · intro e he
    have he' : e ∈ X' := by simpa using he
    have := hX₀X _ (hX'sub he').1
    rwa [Finset.image_image] at this

end CubicSize
