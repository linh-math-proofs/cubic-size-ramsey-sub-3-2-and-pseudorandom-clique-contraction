module

public import Slice

@[expose] public section

/-! # RegPolyad: prefix restriction and the cleaning count (Theorem 3.2, Steps 2a–2b)

Theorem 3.2, Step 2 of the source proof: restricting the dense `r`-graph to a prefix of
`m = T₀!⌊N/T₀!⌋` vertices, and the cleaning count producing a crossing edge `e₀` in a dense
regular polyad.
-/

namespace CubicSize

open Finset

/-! ## Step 2a: restriction to a prefix of `m = T₀!⌊N/T₀!⌋` vertices -/

/-- Each vertex lies in at most `C(N-1, r-1)` edges of an `r`-uniform family. -/
private lemma card_containing {N r : ℕ} (X : Finset (Finset (Fin N))) (hX : IsUnif r X)
    (v : Fin N) : (X.filter (fun e => v ∈ e)).card ≤ (N - 1).choose (r - 1) := by
  classical
  calc (X.filter (fun e => v ∈ e)).card
      ≤ ((univ.erase v).powersetCard (r - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.erase v) ?_ ?_
        · intro e he
          simp only [coe_filter, Set.mem_ofPred_eq] at he
          rw [Finset.mem_coe, mem_powersetCard]
          refine ⟨Finset.erase_subset_erase _ (subset_univ _), ?_⟩
          rw [Finset.card_erase_of_mem he.2, hX e he.1]
        · intro e he f hf hef
          simp only [coe_filter, Set.mem_ofPred_eq] at he hf
          have := congrArg (insert v) hef
          simpa [Finset.insert_erase he.2, Finset.insert_erase hf.2] using this
    _ = (N - 1).choose (r - 1) := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private lemma card_tail (N m : ℕ) :
    (univ.filter (fun v : Fin N => m ≤ v.val)).card = N - m := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have : (univ.filter (fun v : Fin N => m ≤ v.val)).image Fin.val = Finset.Ico m N := by
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [this, Nat.card_Ico]

/-- Restricting an `r`-graph on `Fin N` to the first `m` vertices loses at most
`(N - m)·C(N-1, r-1)` edges. -/
lemma restrict_prefix {N m r : ℕ} (hm : m ≤ N) (X : Finset (Finset (Fin N)))
    (hX : IsUnif r X) :
    ∃ X₀ : Finset (Finset (Fin m)), IsUnif r X₀ ∧
      (∀ e ∈ X₀, e.image (Fin.castLE hm) ∈ X) ∧
      (X.card : ℝ) - ((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ) ≤ X₀.card := by
  classical
  refine ⟨univ.filter (fun e : Finset (Fin m) => e.image (Fin.castLE hm) ∈ X), ?_, ?_, ?_⟩
  · intro e he
    rw [mem_filter] at he
    have := hX _ he.2
    rwa [Finset.card_image_of_injective _ (Fin.castLE_injective hm)] at this
  · intro e he; exact (mem_filter.1 he).2
  · set X₀ := univ.filter (fun e : Finset (Fin m) => e.image (Fin.castLE hm) ∈ X)
    set Y := X.filter (fun e => ∀ v ∈ e, v.val < m)
    have hY : Y.card ≤ X₀.card := by
      refine le_trans ?_ (Finset.card_image_le (f := fun e => e.image (Fin.castLE hm)) (s := X₀))
      refine Finset.card_le_card ?_
      intro e he
      rw [mem_filter] at he
      rw [mem_image]
      refine ⟨univ.filter (fun w : Fin m => Fin.castLE hm w ∈ e), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        convert he.1 using 1
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hx; exact ⟨⟨x.val, he.2 x hx⟩, hx, rfl⟩
      · ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hx; exact ⟨⟨x.val, he.2 x hx⟩, hx, rfl⟩
    have hZ : (X.filter (fun e => ¬ ∀ v ∈ e, v.val < m)).card ≤ (N - m) * (N - 1).choose (r - 1) := by
      calc (X.filter (fun e => ¬ ∀ v ∈ e, v.val < m)).card
          ≤ ((univ.filter (fun v : Fin N => m ≤ v.val)).biUnion
              (fun v => X.filter (fun e => v ∈ e))).card := by
            refine Finset.card_le_card ?_
            intro e he
            rw [mem_filter] at he
            push Not at he
            obtain ⟨v, hv, hvm⟩ := he.2
            rw [mem_biUnion]
            exact ⟨v, by simpa using hvm, mem_filter.2 ⟨he.1, hv⟩⟩
        _ ≤ ∑ v ∈ univ.filter (fun v : Fin N => m ≤ v.val), (X.filter (fun e => v ∈ e)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ v ∈ univ.filter (fun v : Fin N => m ≤ v.val), (N - 1).choose (r - 1) :=
            Finset.sum_le_sum (fun v _ => card_containing X hX v)
        _ = (N - m) * (N - 1).choose (r - 1) := by
            rw [Finset.sum_const, card_tail, smul_eq_mul]
    have hsplit : Y.card + (X.filter (fun e => ¬ ∀ v ∈ e, v.val < m)).card = X.card :=
      Finset.card_filter_add_card_filter_not (s := X) (fun e => ∀ v ∈ e, v.val < m)
    have : X.card ≤ X₀.card + (N - m) * (N - 1).choose (r - 1) := by omega
    have : (X.card : ℝ) ≤ X₀.card + ((N - m : ℕ) : ℝ) * ((N - 1).choose (r - 1) : ℝ) := by
      exact_mod_cast this
    linarith

/-! ## Step 2b: cleaning and a surviving cluster-transversal edge -/

/-- `m^r ≤ 2·r!·C(m,r)` once `m ≥ 2r²` (Bernoulli's inequality). -/
private lemma pow_le_two_factorial_mul_choose {m r : ℕ} (hr : 1 ≤ r) (hm : 2 * r ^ 2 ≤ m) :
    (m : ℝ) ^ r ≤ 2 * (r.factorial : ℝ) * (m.choose r : ℝ) := by
  have hrm : r ≤ m := by nlinarith
  have hmpos : (0 : ℝ) < m := by
    have : 1 ≤ m := le_trans hr hrm
    exact_mod_cast this
  have hdesc : ((m + 1 - r : ℕ) : ℝ) ^ r ≤ (r.factorial : ℝ) * (m.choose r : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_pow]
    exact_mod_cast Nat.pow_sub_le_descFactorial m r
  have hcast : ((m + 1 - r : ℕ) : ℝ) = m * (1 + (-( (r : ℝ) - 1) / m)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have hbern := one_add_mul_le_pow (a := -((r : ℝ) - 1) / m) (by
      have : ((r : ℝ) - 1) / m ≤ 1 := by
        rw [div_le_one hmpos]; have : (r : ℝ) ≤ m := by exact_mod_cast hrm
        linarith
      rw [neg_div]; linarith) r
  have hm' : (2 : ℝ) * (r : ℝ) ^ 2 ≤ m := by exact_mod_cast hm
  have hhalf : (1 : ℝ) / 2 ≤ 1 + (r : ℝ) * (-((r : ℝ) - 1) / m) := by
    have h1 : (r : ℝ) * ((r : ℝ) - 1) / m ≤ 1 / 2 := by
      rw [div_le_iff₀ hmpos]; nlinarith
    have h2 : (r : ℝ) * (-((r : ℝ) - 1) / m) = -((r : ℝ) * ((r : ℝ) - 1) / m) := by ring
    rw [h2]; linarith
  rw [hcast, mul_pow] at hdesc
  have hpow : (m : ℝ) ^ r * (1 / 2) ≤ (m : ℝ) ^ r * (1 + -((r : ℝ) - 1) / m) ^ r :=
    mul_le_mul_of_nonneg_left (hhalf.trans hbern) (by positivity)
  nlinarith

/-! ## Step 2b: structural facts about families of partitions -/

private lemma IsRegular.cap_one' {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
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

/-- Regularity with density `d` yields regularity with density `min d 1`. -/
private lemma IsRegular.min_one' {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r) :
    IsRegular cr j G P (min d 1) δ r := by
  rcases le_total d 1 with hd | hd
  · rwa [min_eq_left hd]
  · rw [min_eq_right hd]; exact h.cap_one' hd

/-- With `r = 0` test tuples, regularity is vacuous. -/
private lemma isRegular_zero {N : ℕ} (cr : Finset (Fin N) → Prop) (j : ℕ)
    (G P : Set (Finset (Fin N))) (d δ : ℝ) : IsRegular cr j G P d δ 0 := by
  intro Q _ _
  simp

/-- Sets with equal images under a map injective on a common superset are equal. -/
private lemma eq_of_image_eq_of_injOn {m : ℕ} {f : Fin m → ℕ} {J T₁ T₂ : Finset (Fin m)}
    (hf : Set.InjOn f (J : Set (Fin m))) (h₁ : T₁ ⊆ J) (h₂ : T₂ ⊆ J)
    (h : T₁.image f = T₂.image f) : T₁ = T₂ := by
  classical
  ext x
  constructor
  · intro hx
    have : f x ∈ T₂.image f := h ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [hf (h₂ hy) (h₁ hx) hyx] at hy
  · intro hx
    have : f x ∈ T₁.image f := h ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [hf (h₁ hy) (h₂ hx) hyx] at hy

/-- In a family of partitions, the level-`j` label of a crossing `j`-set determines the set of
clusters it meets (`1 ≤ j ≤ r - 1`), by induction on `j` from the polyad clause. -/
private lemma label_determines_clusters {m r : ℕ} {a : ℕ → ℕ} {part : ℕ → Finset (Fin m) → ℕ}
    (hfam : IsFamilyOfPartitions r a part) :
    ∀ j, 1 ≤ j → j + 1 ≤ r → ∀ J J' : Finset (Fin m), J.card = j → J'.card = j →
      Crossing (cluster part) J → Crossing (cluster part) J' → part j J = part j J' →
      J.image (cluster part) ⊆ J'.image (cluster part) := by
  classical
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ J J' hJ hJ' _ _ hp
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hJ
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hJ'
    have : cluster part v = cluster part w := hp
    simp [this]
  | succ j hj ih =>
    intro hjr J J' hJ hJ' hcJ hcJ' hp
    have hb := (hfam.2 (j + 1) (by omega) hjr).1 J J' hJ hJ' hcJ hcJ' hp
    simp only [below, Nat.add_sub_cancel] at hb
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    obtain ⟨T, hvT, hTJ, hTc⟩ := Finset.exists_subsuperset_card_eq
      (singleton_subset_iff.2 hv) (by simpa using hj) (by omega : j ≤ J.card)
    have hmem : part j T ∈ (J.powersetCard j).image (part j) :=
      mem_image_of_mem _ (mem_powersetCard.2 ⟨hTJ, hTc⟩)
    rw [hb] at hmem
    obtain ⟨T', hT', hpT⟩ := mem_image.1 hmem
    rw [mem_powersetCard] at hT'
    have hsub := ih (by omega) T T' hTc hT'.2 (hcJ.mono (by exact_mod_cast hTJ))
      (hcJ'.mono (by exact_mod_cast hT'.1)) hpT.symm
    have : cluster part v ∈ T'.image (cluster part) :=
      hsub (mem_image_of_mem _ (hvT (mem_singleton_self v)))
    obtain ⟨u, hu, hu'⟩ := mem_image.1 this
    exact mem_image.2 ⟨u, hT'.1 hu, hu'⟩

/-- **Polyads partition the crossing `r`-sets.** If `J` lies in `K_r` of the polyad of `K`, then
`J` and `K` have the same polyad. -/
private lemma polyad_eq_of_mem_kclique {m r : ℕ} (hr : 3 ≤ r) {a : ℕ → ℕ}
    {part : ℕ → Finset (Fin m) → ℕ} (hfam : IsFamilyOfPartitions r a part)
    {K J : Finset (Fin m)} (hK : K.card = r)
    (hJ : J ∈ KClique (Crossing (cluster part)) r (Polyad part r K)) :
    Polyad part r J = Polyad part r K := by
  classical
  obtain ⟨hJc, hJcr, hJT⟩ := hJ
  have hsub : below part r J ⊆ below part r K := by
    intro y hy
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
    rw [mem_powersetCard] at hT
    exact (hJT T hT.1 (by omega)).2.2
  have hcardJ : (below part r J).card = r := by
    unfold below
    rw [card_image_of_injOn, card_powersetCard, hJc]
    · rw [Nat.choose_symm (by omega), Nat.choose_one_right]
    · intro T₁ h₁ T₂ h₂ hp
      rw [Finset.mem_coe, mem_powersetCard] at h₁ h₂
      have hc₁ : Crossing (cluster part) T₁ := hJcr.mono (by exact_mod_cast h₁.1)
      have hc₂ : Crossing (cluster part) T₂ := hJcr.mono (by exact_mod_cast h₂.1)
      have L := label_determines_clusters hfam (r - 1) (by omega) (by omega)
      exact eq_of_image_eq_of_injOn hJcr h₁.1 h₂.1
        ((L T₁ T₂ h₁.2 h₂.2 hc₁ hc₂ hp).antisymm (L T₂ T₁ h₂.2 h₁.2 hc₂ hc₁ hp.symm))
  have hcardK : (below part r K).card ≤ r := by
    unfold below
    refine (card_image_le).trans ?_
    rw [card_powersetCard, hK, Nat.choose_symm (by omega), Nat.choose_one_right]
  have hbel : below part r J = below part r K :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  unfold Polyad
  rw [hbel]

/-- A crossing `r`-set lies in `K_r` of its own polyad. -/
private lemma self_mem_kclique {m r : ℕ} (hr : 1 ≤ r) {part : ℕ → Finset (Fin m) → ℕ}
    {K : Finset (Fin m)} (hK : K.card = r) (hc : Crossing (cluster part) K) :
    K ∈ KClique (Crossing (cluster part)) r (Polyad part r K) := by
  classical
  refine ⟨hK, hc, fun T hT hTc => ⟨hTc, hc.mono (by exact_mod_cast hT), ?_⟩⟩
  exact mem_image_of_mem _ (mem_powersetCard.2 ⟨hT, by omega⟩)

/-- `K_r(P)` as a finset. -/
private noncomputable def kcF {m : ℕ} (cr : Finset (Fin m) → Prop) (r : ℕ)
    (P : Set (Finset (Fin m))) : Finset (Finset (Fin m)) := by
  classical
  exact (univ.powersetCard r).filter (fun S => S ∈ KClique cr r P)

private lemma coe_kcF {m : ℕ} (cr : Finset (Fin m) → Prop) (r : ℕ) (P : Set (Finset (Fin m))) :
    ((kcF cr r P : Finset (Finset (Fin m))) : Set (Finset (Fin m))) = KClique cr r P := by
  classical
  ext S
  simp only [kcF, coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private lemma mem_kcF {m : ℕ} {cr : Finset (Fin m) → Prop} {r : ℕ} {P : Set (Finset (Fin m))}
    {S : Finset (Fin m)} : S ∈ kcF cr r P ↔ S ∈ KClique cr r P := by
  rw [← Finset.mem_coe, coe_kcF]

/-- A crossing set in a polyad that is regular with density `d < α/4` (tested on `Q_i = P`)
meets `X₀` in at most `(α/4 + δ)|K_r(P)|` sets. -/
private lemma low_count {m r ra : ℕ} {cr : Finset (Fin m) → Prop} {X₀ : Finset (Finset (Fin m))}
    {P : Set (Finset (Fin m))} {d δ c : ℝ} (hra : 1 ≤ ra) (hδ1 : δ ≤ 1)
    (h : IsRegular cr r {S | S ∈ X₀} P d δ ra) (hdc : d + δ ≤ c) :
    ((X₀ ∩ kcF cr r P).card : ℝ) ≤ c * (kcF cr r P).card := by
  classical
  have : Nonempty (Fin ra) := ⟨⟨0, hra⟩⟩
  have hU : (⋃ _i : Fin ra, KClique cr r P) = KClique cr r P := Set.iUnion_const _
  have hK0 : (0 : ℝ) ≤ ((KClique cr r P).ncard : ℝ) := Nat.cast_nonneg _
  have h1 := h (fun _ => P) (fun _ => le_rfl) (by rw [hU]; nlinarith)
  rw [hU, abs_le] at h1
  have e1 : (KClique cr r P).ncard = (kcF cr r P).card := by
    rw [← coe_kcF, Set.ncard_coe_finset]
  have e2 : ({S | S ∈ X₀} ∩ KClique cr r P).ncard = (X₀ ∩ kcF cr r P).card := by
    rw [← coe_kcF, ← Set.ncard_coe_finset, coe_inter]; rfl
  rw [e1, e2] at h1
  rw [e1] at hK0
  nlinarith [h1.2]

/-- **Cleaning count.**  With `η = α/8`, `δ_k ≤ α/(16 r!)` and `m ≥ 2r²`, deleting non-crossing
edges (`≤ η C(m,r)`), edges in irregular polyads (`≤ δ_k m^r ≤ α/8 · C(m,r)`) and edges in
polyads of density `< α/4` (`≤ (α/4 + δ_k) C(m,r)`) removes fewer than `3α/4 · C(m,r)` edges, so
some crossing edge `e₀ ∈ X₀` lies in a polyad w.r.t. which `X₀` is `(d₀, δ_k, r_a)`-regular
with `α/4 ≤ d₀ ≤ 1`. -/
lemma exists_dense_regular_polyad {m r : ℕ} (hr : 3 ≤ r) (α δk : ℝ) (hα : 0 < α)
    (hδk : δk ≤ α / (16 * r.factorial)) (hm : 2 * r ^ 2 ≤ m) (a : ℕ → ℕ) (ra : ℕ)
    (part : ℕ → Finset (Fin m) → ℕ) (hfam : IsFamilyOfPartitions r a part)
    (hnc : (({S : Finset (Fin m) | S.card = r ∧ ¬ Crossing (cluster part) S}.ncard : ℝ)
      ≤ α / 8 * (m.choose r : ℝ)))
    (X₀ : Finset (Finset (Fin m))) (hX₀ : IsUnif r X₀)
    (hreg : IsRegularWrt r {S | S ∈ X₀} δk ra part)
    (hdense : 3 * α / 4 * (m.choose r : ℝ) < X₀.card) :
    ∃ e₀ ∈ X₀, Crossing (cluster part) e₀ ∧ ∃ d₀ : ℝ, α / 4 ≤ d₀ ∧ d₀ ≤ 1 ∧
      IsRegular (Crossing (cluster part)) r {S | S ∈ X₀} (Polyad part r e₀) d₀ δk ra := by
  classical
  set cr := Crossing (cluster part) with hcr
  set G : Set (Finset (Fin m)) := {S | S ∈ X₀} with hG
  set n : ℝ := (m.choose r : ℝ) with hn
  have hr1 : 1 ≤ r := by omega
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hX₀le : (X₀.card : ℝ) ≤ n := by
    have hs : X₀ ⊆ univ.powersetCard r := fun e he => mem_powersetCard.2 ⟨subset_univ _, hX₀ e he⟩
    have := card_le_card hs
    rw [card_powersetCard, card_univ, Fintype.card_fin] at this
    rw [hn]; exact_mod_cast this
  have hnpos : 0 < n := by
    have h0 : (0 : ℝ) ≤ 3 * α / 4 * n := by positivity
    linarith
  have hα43 : α < 4 / 3 := by nlinarith
  have hfact : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hδ16 : δk ≤ α / 16 :=
    hδk.trans (div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith))
  have hδ1 : δk ≤ 1 := by linarith
  have hmpos : (0 : ℝ) < m := by
    have : 1 ≤ m := by nlinarith
    exact_mod_cast this
  have hδ0 : 0 ≤ δk := by
    by_contra h
    push Not at h
    have h1 := hreg
    have h2 : (0 : ℝ) ≤ _ := Nat.cast_nonneg
      {K : Finset (Fin m) | K.card = r ∧ cr K ∧
        ¬ ∃ d : ℝ, 0 ≤ d ∧ IsRegular cr r G (Polyad part r K) d δk ra}.ncard
    have h3 : 0 < (m : ℝ) ^ r := pow_pos hmpos r
    unfold IsRegularWrt at h1
    nlinarith
  by_contra hcon
  have hbad : ∀ e ∈ X₀, cr e → ∀ d : ℝ, α / 4 ≤ d →
      ¬ IsRegular cr r G (Polyad part r e) d δk ra := by
    intro e he hce d hd hR
    exact hcon ⟨e, he, hce, min d 1, le_min hd (by linarith), min_le_right _ _, hR.min_one'⟩
  set NC := X₀.filter (fun e => ¬ cr e) with hNCdef
  set IR := X₀.filter (fun e => cr e ∧
    ¬ ∃ d : ℝ, 0 ≤ d ∧ IsRegular cr r G (Polyad part r e) d δk ra) with hIRdef
  set LO := X₀.filter (fun e => cr e ∧
    ∃ d : ℝ, 0 ≤ d ∧ IsRegular cr r G (Polyad part r e) d δk ra) with hLOdef
  have hcover : X₀ ⊆ NC ∪ IR ∪ LO := by
    intro e he
    by_cases h1 : cr e
    · by_cases h2 : ∃ d : ℝ, 0 ≤ d ∧ IsRegular cr r G (Polyad part r e) d δk ra
      · exact mem_union_right _ (mem_filter.2 ⟨he, h1, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, h1, h2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, h1⟩))
  have hNC : (NC.card : ℝ) ≤ α / 8 * n := by
    refine le_trans ?_ hnc
    have hs : (NC : Set (Finset (Fin m))) ⊆ {S | S.card = r ∧ ¬ cr S} := by
      intro e he
      rw [coe_filter] at he
      exact ⟨hX₀ e he.1, he.2⟩
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hs (Set.toFinite _)
  have hIR : (IR.card : ℝ) ≤ α / 8 * n := by
    refine le_trans ?_ (le_trans hreg ?_)
    · have hs : (IR : Set (Finset (Fin m))) ⊆ {K : Finset (Fin m) | K.card = r ∧ cr K ∧
          ¬ ∃ d : ℝ, 0 ≤ d ∧ IsRegular cr r G (Polyad part r K) d δk ra} := by
        intro e he
        rw [coe_filter] at he
        exact ⟨hX₀ e he.1, he.2.1, he.2.2⟩
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hs (Set.toFinite _)
    · have hp := pow_le_two_factorial_mul_choose hr1 hm
      have hf0 : (0 : ℝ) < r.factorial := by linarith
      calc δk * (m : ℝ) ^ r ≤ α / (16 * r.factorial) * (m : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hδk (by positivity)
        _ ≤ α / (16 * r.factorial) * (2 * r.factorial * n) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = α / 8 * n := by field_simp; ring
  have hLO : (LO.card : ℝ) ≤ (α / 4 + δk) * n := by
    rcases Nat.eq_zero_or_pos ra with h0 | hra
    · have : LO.card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro e he ⟨hce, -⟩
        subst h0
        exact hbad e he hce (α / 4) le_rfl (isRegular_zero _ _ _ _ _ _)
      rw [this]
      push_cast
      have : 0 ≤ α / 4 + δk := by linarith
      positivity
    · set C : Finset (Fin m) → Finset (Finset (Fin m)) :=
        fun e => kcF cr r (Polyad part r e) with hC
      set t := LO.image C with ht
      have hsubU : LO ⊆ t.biUnion (fun B => X₀ ∩ B) := by
        intro e he
        obtain ⟨heX, hce, -⟩ := mem_filter.1 he
        rw [mem_biUnion]
        exact ⟨C e, mem_image_of_mem _ he, mem_inter.2 ⟨heX,
          mem_kcF.2 (self_mem_kclique hr1 (hX₀ e heX) hce)⟩⟩
      have hterm : ∀ B ∈ t, ((X₀ ∩ B).card : ℝ) ≤ (α / 4 + δk) * B.card := by
        intro B hB
        obtain ⟨e, he, rfl⟩ := mem_image.1 hB
        obtain ⟨heX, hce, d, -, hR⟩ := mem_filter.1 he
        have hdlt : d < α / 4 := by
          by_contra h
          push Not at h
          exact hbad e heX hce d h hR
        exact low_count hra hδ1 hR (by linarith)
      have hdisj : (t : Set (Finset (Finset (Fin m)))).PairwiseDisjoint id := by
        intro B₁ h₁ B₂ h₂ hne
        obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 (Finset.mem_coe.1 h₁)
        obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 (Finset.mem_coe.1 h₂)
        refine Finset.disjoint_left.2 fun S hS1 hS2 => hne ?_
        have k1 := polyad_eq_of_mem_kclique hr hfam (hX₀ e₁ (mem_filter.1 he₁).1)
          (mem_kcF.1 hS1)
        have k2 := polyad_eq_of_mem_kclique hr hfam (hX₀ e₂ (mem_filter.1 he₂).1)
          (mem_kcF.1 hS2)
        simp only [hC]
        rw [← k1, ← k2]
      have hsumB : ∑ B ∈ t, (B.card : ℝ) ≤ n := by
        have he : ∑ B ∈ t, B.card = (t.biUnion id).card := (card_biUnion hdisj).symm
        have hsub : t.biUnion id ⊆ univ.powersetCard r := by
          intro S hS
          obtain ⟨B, hB, hSB⟩ := mem_biUnion.1 hS
          obtain ⟨e, -, rfl⟩ := mem_image.1 hB
          exact mem_powersetCard.2 ⟨subset_univ _, (mem_kcF.1 hSB).1⟩
        have := card_le_card hsub
        rw [card_powersetCard, card_univ, Fintype.card_fin, ← he] at this
        rw [hn]; exact_mod_cast this
      calc (LO.card : ℝ) ≤ ((t.biUnion fun B => X₀ ∩ B).card : ℝ) := by
            exact_mod_cast card_le_card hsubU
        _ ≤ ∑ B ∈ t, ((X₀ ∩ B).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ B ∈ t, (α / 4 + δk) * (B.card : ℝ) := sum_le_sum hterm
        _ = (α / 4 + δk) * ∑ B ∈ t, (B.card : ℝ) := by rw [mul_sum]
        _ ≤ (α / 4 + δk) * n := mul_le_mul_of_nonneg_left hsumB (by linarith)
  have htot : (X₀.card : ℝ) ≤ NC.card + IR.card + LO.card := by
    have := (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_right hδ16 hn0, mul_pos hα hnpos]

end CubicSize
