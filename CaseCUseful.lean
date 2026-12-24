module

public import CaseCDefs
public import CaseCShellEdges
public import CaseCCount
public import EmbedCaseBAux

@[expose] public section

/-! # CaseCUseful: few non-useful pairs and Markov's inequality

Section 3.2 of the source proof, Case (c):

* `nonuseful_pairs_le`: at most `2 √ε_{r-1} |𝒩_h|_G |𝒩_h^*|_G` pairs `(N_h, N_h^*)` of copies
  are not useful — pairs with intersecting images (`overlap_pairs_le`, `s ≥ s₀`) plus disjoint
  pairs whose glued copy of `𝒩_h ∪ 𝒩_h^*` is atypical for the dense extension lemma into `ℱ`
  (`denseExt_induced`, `denseCount_induced`, (E2)), compared with the counting lemma for
  `𝒩_h` and `𝒩_h^*`;
* `not_goodN_le`: by Markov, at most `ε_{r-1}^{1/4} |𝒩_h|_G` copies of `𝒩_h` lie outside `𝒰`.
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-! ## Markov's inequality on fibres -/

/-- The fibre of the pair set over `a` is in bijection with the partners of `a`. -/
private lemma fiber_ncard_eq {α β : Type*} [Finite α] [Finite β] (A : Set α) (B : Set β)
    (R : α → β → Prop) {a : α} (ha : a ∈ A) :
    {p : α × β | p ∈ {p : α × β | p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2} ∧ p.1 = a}.ncard =
      {g | g ∈ B ∧ R a g}.ncard := by
  have hset : {p : α × β | p ∈ {p : α × β | p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2} ∧ p.1 = a} =
      (fun g => (a, g)) '' {g | g ∈ B ∧ R a g} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hy, hR⟩, rfl⟩
      exact ⟨y, ⟨hy, hR⟩, rfl, rfl⟩
    · rintro ⟨g, ⟨hg, hR⟩, rfl, rfl⟩
      exact ⟨⟨ha, hg, hR⟩, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ (fun g g' h => by simpa using h)]

/-- **Markov:** if at most `2 q² |A| |B|` pairs of `A × B` are related, then at most `q |A|`
elements of `A` have more than `2 q |B|` partners. -/
private lemma markov_pairs {α β : Type*} [Finite α] [Finite β] (A : Set α) (B : Set β)
    (R : α → β → Prop) {q : ℝ} (hq : 0 ≤ q)
    (hP : ({p : α × β | p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2}.ncard : ℝ) ≤
      2 * q ^ 2 * (A.ncard : ℝ) * (B.ncard : ℝ)) :
    ({a | a ∈ A ∧ ¬ ({g | g ∈ B ∧ R a g}.ncard : ℝ) ≤ 2 * q * (B.ncard : ℝ)}.ncard : ℝ) ≤
      q * (A.ncard : ℝ) := by
  set P := {p : α × β | p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2}
  set bad := {a | a ∈ A ∧ ¬ ({g | g ∈ B ∧ R a g}.ncard : ℝ) ≤ 2 * q * (B.ncard : ℝ)}
  have hB0 : (0 : ℝ) ≤ B.ncard := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A.ncard := Nat.cast_nonneg _
  rcases (mul_nonneg hq hB0).eq_or_lt with h0 | hpos
  · -- `q |B| = 0`: no element is bad.
    have hP0 : (P.ncard : ℝ) ≤ 0 := by
      calc (P.ncard : ℝ) ≤ 2 * q ^ 2 * (A.ncard : ℝ) * (B.ncard : ℝ) := hP
        _ = 2 * q * (A.ncard : ℝ) * (q * B.ncard) := by ring
        _ = 0 := by rw [← h0]; ring
    have hbad : bad = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le, bad]
      intro ha hlt
      have hne : ({g | g ∈ B ∧ R a g}).Nonempty := by
        apply Set.nonempty_of_ncard_ne_zero
        intro hz
        rw [hz, Nat.cast_zero] at hlt
        linarith [mul_nonneg hq hB0]
      obtain ⟨g, hg, hR⟩ := hne
      have hmem : (a, g) ∈ P := ⟨ha, hg, hR⟩
      have : 0 < P.ncard := (Set.ncard_pos (Set.toFinite P)).mpr ⟨_, hmem⟩
      have : (1 : ℝ) ≤ P.ncard := by exact_mod_cast this
      linarith
    rw [hbad, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg hq hA0
  · have hfib : ∀ a ∈ bad, 2 * q * (B.ncard : ℝ) ≤
        ({p | p ∈ P ∧ (Prod.fst p) = a}.ncard : ℝ) := by
      intro a ha
      rw [fiber_ncard_eq A B R ha.1]
      exact (not_le.mp ha.2).le
    have h1 := card_mul_le_of_fiber Prod.fst P bad _ hfib
    have h2 : (bad.ncard : ℝ) * (2 * q * B.ncard) ≤ (q * A.ncard) * (2 * q * B.ncard) := by
      calc _ ≤ (P.ncard : ℝ) := h1
        _ ≤ _ := hP
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by linarith)

/-! ## Non-useful pairs: combinatorial reductions -/

/-- No face of `∂H` inside `V(𝒩_h) ∪ V(𝒩_h^*)` meets both `L_1` and `L_3` (it would span
distances differing by `2`). -/
private lemma pair_split (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    {i : ℕ} (hi : 2 ≤ i) {e : Finset (Fin m)} (he : e ∈ bdry H i)
    (heP : e ⊆ nbrSet H U h ∪ layer H U h 3) :
    e ⊆ nbrSet H U h ∨ e ⊆ layer H U h 3 := by
  by_cases hA : ∃ y ∈ e, y ∈ nbrSet H U h
  · obtain ⟨y, hye, hyA⟩ := hA
    left
    have hPU : nbrSet H U h ∪ layer H U h 3 ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rw [nbrSet_eq_layer_one] at hx
        exact Finset.mem_of_mem_erase (layer_succ_subset H U h 0 hx)
      · exact Finset.mem_of_mem_erase (layer_succ_subset H U h 2 hx)
    have hy1 : y ∈ distBall H U h 1 := by
      rw [nbrSet_eq_layer_one] at hyA
      exact (Finset.mem_sdiff.mp hyA).1
    have h2 := face_distBall hi he (heP.trans hPU) hye hy1
    intro x hx
    rcases Finset.mem_union.mp (heP hx) with hxA | hxB
    · exact hxA
    · exfalso
      have : x ∈ layer H U h (2 + 1) := hxB
      exact (Finset.mem_sdiff.mp this).2 (h2 hx)
  · right
    push Not at hA
    intro x hx
    rcases Finset.mem_union.mp (heP hx) with hxA | hxB
    · exact absurd hxA (hA x hx)
    · exact hxB

/-- Pairs that are not useful either overlap or are atypical. -/
private lemma nonuseful_subset (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ) (ε : ℝ)
    (U : Finset (Fin m)) (h : Fin m) :
    {p : ({x // x ∈ nbrSet H U h} → Fin N) × ({x // x ∈ layer H U h 3} → Fin N) |
        p.1 ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        p.2 ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧
        ¬ IsUseful cls G ψ H d s ε U h p.1 p.2} ⊆
      {p : ({x // x ∈ nbrSet H U h} → Fin N) × ({x // x ∈ layer H U h 3} → Fin N) |
        (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
        ¬ Disjoint (Set.range p.1) (Set.range p.2)} ∪
      {p : ({x // x ∈ nbrSet H U h} → Fin N) × ({x // x ∈ layer H U h 3} → Fin N) |
        p.1 ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        p.2 ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧
        Disjoint (Set.range p.1) (Set.range p.2) ∧
        ¬ |((ExtToL (r - 1) (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
            (glueOn p.1 p.2)).ncard : ℝ) - pairTarget (r := r) H d s U h|
          ≤ ε * pairTarget (r := r) H d s U h} := by
  rintro p ⟨h1, h2, h3⟩
  by_cases hd : Disjoint (Set.range p.1) (Set.range p.2)
  · exact Or.inr ⟨h1, h2, hd, fun ht => h3 ⟨hd, ht⟩⟩
  · exact Or.inl ⟨h1.2.1, h2.2.1, hd⟩

/-- Gluing sends atypical disjoint pairs injectively to atypical copies of `𝒩_h ∪ 𝒩_h^*`. -/
private lemma atypical_pairs_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {d : ℕ → ℝ} {s : ℕ} {ε : ℝ}
    {U : Finset (Fin m)} {h : Fin m} :
    {p : ({x // x ∈ nbrSet H U h} → Fin N) × ({x // x ∈ layer H U h 3} → Fin N) |
        p.1 ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        p.2 ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧
        Disjoint (Set.range p.1) (Set.range p.2) ∧
        ¬ |((ExtToL (r - 1) (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
            (glueOn p.1 p.2)).ncard : ℝ) - pairTarget (r := r) H d s U h|
          ≤ ε * pairTarget (r := r) H d s U h}.ncard ≤
      {f₀ | f₀ ∈ Copies (r - 1) cls G ψ (bdry H) (pairSet H U h) ∧
        ¬ |((ExtToL (r - 1) (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h) f₀).ncard : ℝ) -
            (s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) * ∏ i ∈ Finset.Icc 2 (r - 1),
              d i ^ (edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (pairSet H U h))|
          ≤ ε * ((s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) *
            ∏ i ∈ Finset.Icc 2 (r - 1),
              d i ^ (edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (pairSet H U h)))}.ncard := by
  have hAB := disjoint_nbrSet_layer_three H U h
  refine Set.ncard_le_ncard_of_injOn (fun p => glueOn p.1 p.2) ?_
    (fun p _ q _ hpq => glueOn_injective2 hAB hpq) (Set.toFinite _)
  rintro p ⟨h1, h2, hd, ht⟩
  refine ⟨?_, ht⟩
  refine glueOn_mem_copies hAB ?_ (copies_mono_top (Nat.sub_le r 1) h1)
    (copies_mono_top (Nat.sub_le r 1) h2) hd
  intro i hi _ e he heP
  exact pair_split H hi he heP

/-! ## Non-useful pairs: the constants -/

/-- `∏_{i=2}^r d_i = (∏_{i=2}^{r-1} d_i) d_r`. -/
private lemma prod_Icc_split {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Icc 2 r, f i = (∏ i ∈ Finset.Icc 2 (r - 1), f i) * f r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Finset.prod_Icc_succ_top (by omega)]
  simp

/-- `√ε_{r-1} ≤ d_r^{2 Δ_cx^4} / 1600`, `0 < ε_{r-1} ≤ 1`. -/
private lemma eps_bounds {r Δc : ℕ} {d : ℕ → ℝ} {εr εr1 : ℝ} (hr : 2 ≤ r)
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hεr : 0 < εr)
    (hεr_le : εr ≤ d r ^ (2 * Δc ^ 3) / 100)
    (hεr1_def : εr1 = εr ^ 2 / 256 *
      (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * Δc ^ 4 + Δc ^ 2))) :
    Real.sqrt εr1 ≤ d r ^ (2 * Δc ^ 4) / 1600 ∧ 0 < εr1 ∧ εr1 ≤ 1 := by
  have hdr := hd r hr le_rfl
  have hlow : 0 ≤ ∏ i ∈ Finset.Icc 2 (r - 1), d i :=
    Finset.prod_nonneg fun i hi => (hd i (Finset.mem_Icc.mp hi).1 (by
      have := (Finset.mem_Icc.mp hi).2; omega)).1.le
  have hlow1 : ∏ i ∈ Finset.Icc 2 (r - 1), d i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (hd i (Finset.mem_Icc.mp hi).1 (by
      have := (Finset.mem_Icc.mp hi).2; omega)).1.le) (fun i hi => (hd i
      (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)).2)
  have hpos : 0 < ∏ i ∈ Finset.Icc 2 r, d i :=
    Finset.prod_pos fun i hi => (hd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1
  have hPr : ∏ i ∈ Finset.Icc 2 r, d i ≤ d r := by
    rw [prod_Icc_split hr]
    calc _ ≤ 1 * d r := mul_le_mul_of_nonneg_right hlow1 hdr.1.le
      _ = d r := one_mul _
  have hεr1 : εr ≤ 1 / 100 := by
    have : d r ^ (2 * Δc ^ 3) ≤ 1 := pow_le_one₀ hdr.1.le hdr.2
    linarith
  set k := 4 * (2 * Δc ^ 4 + Δc ^ 2)
  have hpow : (∏ i ∈ Finset.Icc 2 r, d i) ^ k ≤ (d r ^ (2 * Δc ^ 4)) ^ 2 := by
    rw [← pow_mul]
    calc _ ≤ d r ^ k := pow_le_pow_left₀ hpos.le hPr k
      _ ≤ d r ^ (2 * Δc ^ 4 * 2) := pow_le_pow_of_le_one hdr.1.le hdr.2 (by omega)
  have hdp : 0 ≤ d r ^ (2 * Δc ^ 4) := pow_nonneg hdr.1.le _
  have hdp1 : d r ^ (2 * Δc ^ 4) ≤ 1 := pow_le_one₀ hdr.1.le hdr.2
  have hPk : 0 < (∏ i ∈ Finset.Icc 2 r, d i) ^ k := pow_pos hpos _
  have hε2 : εr ^ 2 ≤ 1 / 10000 := by nlinarith
  have hle : εr1 ≤ (d r ^ (2 * Δc ^ 4) / 1600) ^ 2 := by
    rw [hεr1_def]
    have : εr ^ 2 / 256 * (∏ i ∈ Finset.Icc 2 r, d i) ^ k ≤
        (1 / 10000) / 256 * (d r ^ (2 * Δc ^ 4)) ^ 2 := by
      apply mul_le_mul (by linarith) hpow hPk.le (by norm_num)
    calc _ ≤ _ := this
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc Real.sqrt εr1 ≤ Real.sqrt ((d r ^ (2 * Δc ^ 4) / 1600) ^ 2) := Real.sqrt_le_sqrt hle
      _ = _ := Real.sqrt_sq (by positivity)
  · rw [hεr1_def]; positivity
  · calc εr1 ≤ _ := hle
      _ ≤ 1 := by
        have : d r ^ (2 * Δc ^ 4) / 1600 ≤ 1 := by linarith
        nlinarith

/-- `ε (1 + ε) ≤ (√ε / 2) D` once `√ε ≤ D' / 1600 ≤ D / 1600` and `0 < ε ≤ 1`. -/
private lemma eps_mul_le {e D D' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hsq : Real.sqrt e ≤ D' / 1600) (hD : D' ≤ D) : e * (1 + e) ≤ Real.sqrt e / 2 * D := by
  have hs0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  have hee : e = Real.sqrt e * Real.sqrt e := (Real.mul_self_sqrt he0.le).symm
  have : Real.sqrt e * (1 + e) ≤ D / 2 := by nlinarith
  calc e * (1 + e) = Real.sqrt e * (Real.sqrt e * (1 + e)) := by rw [← mul_assoc, ← hee]
    _ ≤ Real.sqrt e * (D / 2) := mul_le_mul_of_nonneg_left this hs0
    _ = _ := by ring

/-- **Few non-useful pairs.** -/
lemma nonuseful_pairs_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    {εr εr1 : ℝ} (hεr : 0 < εr)
    (hdense : DenseAt cls G d s εr1 ((Δ * 2 ^ r) ^ 5))
    (hεr_le : εr ≤ d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100)
    (hεr1_def : εr1 = εr ^ 2 / 256 *
      (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)))
    (hs0 : 2 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 4 /
      (Real.sqrt εr1 * ∏ i ∈ Finset.Icc 2 r, d i ^ (2 * (Δ * 2 ^ r) ^ 4)) ≤ s)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card) :
    ({p : ({x // x ∈ nbrSet H U h} → Fin N) × ({x // x ∈ layer H U h 3} → Fin N) |
        p.1 ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        p.2 ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧
        ¬ IsUseful cls G ψ H d s εr1 U h p.1 p.2}.ncard : ℝ) ≤
      2 * Real.sqrt εr1 * ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) *
        ((Copies r cls G ψ (bdry H) (layer H U h 3)).ncard : ℝ) := by
  set A := nbrSet H U h with hAdef
  set B := layer H U h 3 with hBdef
  set Δc := Δ * 2 ^ r with hΔc
  have hr3 := hB.hr
  have hΔc2 : 2 ≤ Δc := le_mul_of_le_of_one_le hB.hΔ (Nat.one_le_two_pow)
  have hK := bdry_isComplex ψ H hB.hψ
  -- sizes
  have hAc : A.card ≤ Δc := by
    have := card_layer_le hB.hψ hB.hdeg U h 1
    rw [pow_one, ← nbrSet_eq_layer_one] at this; exact this
  have hBc : B.card ≤ Δc ^ 3 := card_layer_le hB.hψ hB.hdeg U h 3
  have hA1 : 1 ≤ A.card := by
    have := layer_nonempty hB.hψ hB.hdeg hB.hΔ U h hC le_rfl (by norm_num)
    rw [← nbrSet_eq_layer_one] at this; exact Finset.card_pos.mpr this
  have hPc : (pairSet H U h).card = A.card + B.card := card_pairSet H U h
  have hF := card_fSet H U h
  have hL2 : 1 ≤ (layer H U h 2).card :=
    Finset.card_pos.mpr (layer_nonempty hB.hψ hB.hdeg hB.hΔ U h hC (by norm_num) (by norm_num))
  have hFle : (fSet H U h).card ≤ Δc ^ 5 := by
    have h1 : (fSet H U h).card ≤ 2 * Δc ^ 3 := card_fSet_le hB.hψ hB.hdeg hB.hΔ U h
    have : 2 * Δc ^ 3 ≤ Δc ^ 5 := by
      have : 4 ≤ Δc ^ 2 := by nlinarith
      calc 2 * Δc ^ 3 ≤ Δc ^ 2 * Δc ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = Δc ^ 5 := by ring
    omega
  -- the edge-count bound `e_i(P) ≤ 2 Δ_cx^4`
  have heP : ∀ i, 2 ≤ i → edgesIn (bdry H) i (pairSet H U h) ≤ 2 * Δc ^ 4 := by
    intro i hi
    have h1 : edgesIn (bdry H) i (pairSet H U h) ≤ (pairSet H U h).card * Δc :=
      edgesIn_le_card_mul hB.hψ hB.hdeg hi (pairSet H U h)
    have : (pairSet H U h).card ≤ 2 * Δc ^ 3 := by
      have : Δc ≤ Δc ^ 3 := Nat.le_self_pow (by norm_num) _
      omega
    calc _ ≤ _ := h1
      _ ≤ 2 * Δc ^ 3 * Δc := Nat.mul_le_mul_right _ this
      _ = 2 * Δc ^ 4 := by ring
  obtain ⟨hsq, hε0, hε1⟩ := eps_bounds (Δc := Δc) (by omega) hB.hd hεr hεr_le hεr1_def
  have hdr := hB.hd r (by omega) le_rfl
  have hdi : ∀ i ∈ Finset.Icc 2 r, 0 < d i ∧ d i ≤ 1 := fun i hi =>
    hB.hd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  -- counting lemma for `𝒩_h` and `𝒩_h^*`
  set E : ℕ → Finset (Fin m) → ℝ := fun top S =>
    ∏ i ∈ Finset.Icc 2 top, d i ^ edgesIn (bdry H) i S with hE
  set NG := ((Copies r cls G ψ (bdry H) A).ncard : ℝ)
  set NS := ((Copies r cls G ψ (bdry H) B).ncard : ℝ)
  set CP := ((Copies (r - 1) cls G ψ (bdry H) (pairSet H U h)).ncard : ℝ)
  have hA5 : A.card ≤ Δc ^ 5 := hAc.trans (Nat.le_self_pow (by norm_num) _)
  have hB5 : B.card ≤ Δc ^ 5 := hBc.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hNG : (1 - α' / 16) * ((s : ℝ) ^ A.card * E r A) ≤ NG := by
    have := (abs_le.mp (countsAt_induced hcnt hK A hA5)).1
    linarith
  have hNS : (1 - α' / 16) * ((s : ℝ) ^ B.card * E r B) ≤ NS := by
    have := (abs_le.mp (countsAt_induced hcnt hK B hB5)).1
    linarith
  have hPF : (pairSet H U h).card ≤ Δc ^ 5 := le_trans (by omega) hFle
  have hCP : CP ≤ (1 + εr1) * ((s : ℝ) ^ (pairSet H U h).card * E (r - 1) (pairSet H U h)) := by
    have := (abs_le.mp (denseCount_induced hdense hK (pairSet H U h) hPF)).2
    linarith
  -- atypical disjoint pairs
  have hY := denseExt_induced hdense hK (pairSet_subset_fSet H U h) (by omega) (by omega) hFle
  have hX := Set.ncard_le_ncard (nonuseful_subset cls G ψ H d s εr1 U h) (Set.toFinite _)
  have hX12 := (Set.ncard_union_le _ _).trans' hX
  have hX2 := atypical_pairs_le (cls := cls) (G := G) (ψ := ψ) (H := H) (d := d) (s := s)
    (ε := εr1) (U := U) (h := h)
  have hX1 := overlap_pairs_le hB.hcls ψ (disjoint_nbrSet_layer_three H U h)
  -- the main term `M = s^{|P|} ∏_{i=2}^r d_i^{e_i(P)}`
  set n := (pairSet H U h).card with hn
  set Mv := (s : ℝ) ^ n * E r (pairSet H U h) with hMv
  have hE_nonneg : ∀ top, top ≤ r → ∀ S, 0 ≤ E top S := fun top ht S =>
    Finset.prod_nonneg fun i hi => pow_nonneg (hB.hd i (Finset.mem_Icc.mp hi).1
      ((Finset.mem_Icc.mp hi).2.trans ht)).1.le _
  have hM : ((s : ℝ) ^ A.card * E r A) * ((s : ℝ) ^ B.card * E r B) = Mv := by
    have hEP : E r A * E r B = E r (pairSet H U h) := by
      simp only [hE, ← Finset.prod_mul_distrib, ← pow_add]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [edgesIn_pairSet H U h (Finset.mem_Icc.mp hi).1]
    rw [hMv, ← hEP, show n = A.card + B.card from hPc, pow_add]; ring
  have hEsplit : E r (pairSet H U h) =
      E (r - 1) (pairSet H U h) * d r ^ edgesIn (bdry H) r (pairSet H U h) :=
    prod_Icc_split (by omega) _
  have hα1 : α' ≤ 1 := by
    have h1 := hB.hα'1
    have : (1 : ℝ) ≤ 4 * ((Δc : ℕ) : ℝ) ^ 5 := by
      have : (1 : ℝ) ≤ (Δc : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δc)
      nlinarith [one_le_pow₀ this (n := 5)]
    calc α' ≤ _ := h1
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  have hTA : 0 ≤ (s : ℝ) ^ A.card * E r A := mul_nonneg (by positivity) (hE_nonneg r le_rfl A)
  have hTB : 0 ≤ (s : ℝ) ^ B.card * E r B := mul_nonneg (by positivity) (hE_nonneg r le_rfl B)
  have hMv0 : 0 ≤ Mv := by rw [← hM]; exact mul_nonneg hTA hTB
  have hNGNS : Mv ≤ 2 * (NG * NS) := by
    have h1 : (1 - α' / 16) * ((s : ℝ) ^ A.card * E r A) * ((1 - α' / 16) *
        ((s : ℝ) ^ B.card * E r B)) ≤ NG * NS :=
      mul_le_mul hNG hNS (mul_nonneg (by linarith [hB.hα']) hTB)
        (le_trans (mul_nonneg (by linarith [hB.hα']) hTA) hNG)
    have h2 : (1 - α' / 16) * ((s : ℝ) ^ A.card * E r A) * ((1 - α' / 16) *
        ((s : ℝ) ^ B.card * E r B)) = (1 - α' / 16) ^ 2 * Mv := by rw [← hM]; ring
    rw [h2] at h1
    have : (1 / 2 : ℝ) ≤ (1 - α' / 16) ^ 2 := by nlinarith [hB.hα']
    nlinarith
  -- overlapping pairs: `|A| |B| s^{|P|-1} ≤ (√ε/2) M`
  have hsqrt0 : 0 < Real.sqrt εr1 := Real.sqrt_pos.mpr hε0
  set Q2 := ∏ i ∈ Finset.Icc 2 r, d i ^ (2 * Δc ^ 4) with hQ2
  have hQ2pos : 0 < Q2 := Finset.prod_pos fun i hi => pow_pos (hdi i hi).1 _
  have hQ2le : Q2 ≤ E r (pairSet H U h) :=
    Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hdi i hi).1.le _) fun i hi =>
      pow_le_pow_of_le_one (hdi i hi).1.le (hdi i hi).2 (heP i (Finset.mem_Icc.mp hi).1)
  have hs0' : 2 * (Δc : ℝ) ^ 4 ≤ s * (Real.sqrt εr1 * Q2) :=
    (div_le_iff₀ (mul_pos hsqrt0 hQ2pos)).mp hs0
  have hI : (A.card : ℝ) * B.card * (s : ℝ) ^ (A.card + B.card - 1) ≤
      Real.sqrt εr1 / 2 * Mv := by
    have hAB : (A.card : ℝ) * B.card ≤ (Δc : ℝ) ^ 4 := by
      have : A.card * B.card ≤ Δc ^ 4 := by
        calc A.card * B.card ≤ Δc * Δc ^ 3 := Nat.mul_le_mul hAc hBc
          _ = Δc ^ 4 := by ring
      exact_mod_cast this
    have hsn : (s : ℝ) ^ (A.card + B.card - 1) * s = (s : ℝ) ^ n := by
      rw [← pow_succ, hPc]; congr 1; omega
    have hspos : 0 ≤ (s : ℝ) ^ (A.card + B.card - 1) := by positivity
    have h1 : 2 * ((A.card : ℝ) * B.card * (s : ℝ) ^ (A.card + B.card - 1)) ≤
        s * (Real.sqrt εr1 * Q2) * (s : ℝ) ^ (A.card + B.card - 1) := by
      calc 2 * ((A.card : ℝ) * B.card * (s : ℝ) ^ (A.card + B.card - 1))
          = 2 * ((A.card : ℝ) * B.card) * (s : ℝ) ^ (A.card + B.card - 1) := by ring
        _ ≤ 2 * (Δc : ℝ) ^ 4 * (s : ℝ) ^ (A.card + B.card - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hspos
        _ ≤ _ := mul_le_mul_of_nonneg_right hs0' hspos
    have h2 : s * (Real.sqrt εr1 * Q2) * (s : ℝ) ^ (A.card + B.card - 1) =
        Real.sqrt εr1 * Q2 * (s : ℝ) ^ n := by rw [← hsn]; ring
    have h3 : Real.sqrt εr1 * Q2 * (s : ℝ) ^ n ≤ Real.sqrt εr1 * Mv := by
      rw [hMv, mul_comm ((s : ℝ) ^ n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2le hsqrt0.le)
        (by positivity)
    linarith
  -- atypical pairs: `ε (1 + ε) s^{|P|} ∏_{i=2}^{r-1} d_i^{e_i(P)} ≤ (√ε/2) M`
  have hII : εr1 * CP ≤ Real.sqrt εr1 / 2 * Mv := by
    have hD : d r ^ (2 * Δc ^ 4) ≤ d r ^ edgesIn (bdry H) r (pairSet H U h) :=
      pow_le_pow_of_le_one hdr.1.le hdr.2 (heP r (by omega))
    have hT0 : 0 ≤ (s : ℝ) ^ n * E (r - 1) (pairSet H U h) :=
      mul_nonneg (by positivity) (hE_nonneg _ (Nat.sub_le r 1) _)
    have hc := eps_mul_le hε0 hε1 hsq hD
    calc εr1 * CP ≤ εr1 * ((1 + εr1) * ((s : ℝ) ^ n * E (r - 1) (pairSet H U h))) :=
          mul_le_mul_of_nonneg_left hCP hε0.le
      _ = εr1 * (1 + εr1) * ((s : ℝ) ^ n * E (r - 1) (pairSet H U h)) := by ring
      _ ≤ Real.sqrt εr1 / 2 * d r ^ edgesIn (bdry H) r (pairSet H U h) *
            ((s : ℝ) ^ n * E (r - 1) (pairSet H U h)) :=
          mul_le_mul_of_nonneg_right hc hT0
      _ = Real.sqrt εr1 / 2 * Mv := by rw [hMv, hEsplit]; ring
  -- assembly
  have hX2' : (_ : ℝ) ≤ εr1 * CP := (Nat.cast_le.mpr hX2).trans hY
  have hXr := (Nat.cast_le (α := ℝ)).mpr hX12
  push_cast at hXr
  calc _ ≤ _ := hXr
    _ ≤ Real.sqrt εr1 / 2 * Mv + Real.sqrt εr1 / 2 * Mv := add_le_add (hX1.trans hI) (hX2'.trans hII)
    _ = Real.sqrt εr1 * Mv := by ring
    _ ≤ Real.sqrt εr1 * (2 * (NG * NS)) := mul_le_mul_of_nonneg_left hNGNS hsqrt0.le
    _ = _ := by ring

/-- **Markov:** few copies of `𝒩_h` outside `𝒰`. -/
lemma not_goodN_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    {εr εr1 : ℝ} (hεr : 0 < εr)
    (hdense : DenseAt cls G d s εr1 ((Δ * 2 ^ r) ^ 5))
    (hεr_le : εr ≤ d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100)
    (hεr1_def : εr1 = εr ^ 2 / 256 *
      (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)))
    (hs0 : 2 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 4 /
      (Real.sqrt εr1 * ∏ i ∈ Finset.Icc 2 r, d i ^ (2 * (Δ * 2 ^ r) ^ 4)) ≤ s)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card) :
    ({f₀ | f₀ ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        f₀ ∉ goodN cls G ψ H d s εr1 U h}.ncard : ℝ) ≤
      Real.sqrt (Real.sqrt εr1) * ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) := by
  have hpairs := nonuseful_pairs_le hB hcnt hεr hdense hεr_le hεr1_def hs0 U h hh hC
  have hq2 : Real.sqrt (Real.sqrt εr1) ^ 2 = Real.sqrt εr1 :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hset : {f₀ | f₀ ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        f₀ ∉ goodN cls G ψ H d s εr1 U h} =
      {a | a ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        ¬ ({g | g ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧
            ¬ IsUseful cls G ψ H d s εr1 U h a g}.ncard : ℝ) ≤
          2 * Real.sqrt (Real.sqrt εr1) *
            ((Copies r cls G ψ (bdry H) (layer H U h 3)).ncard : ℝ)} := by
    ext f₀
    simp only [goodN, badPartners, Set.mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
  rw [hset]
  refine markov_pairs _ _ (fun a g => ¬ IsUseful cls G ψ H d s εr1 U h a g)
    (Real.sqrt_nonneg _) ?_
  rw [hq2]
  exact hpairs

end CubicSize
