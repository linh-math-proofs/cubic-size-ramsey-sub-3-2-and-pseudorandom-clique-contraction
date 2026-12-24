module

public import CaseCFiberB
public import CaseCUseful

@[expose] public section

/-! # CaseCMass: the atypical mass estimate of Case (c)

Section 3.2 of the source proof, Case (c):

* `atyp_le`: at most `ε_r |𝒩_h|_G` copies of `𝒩_h` are atypical (`𝒯` fails), by the
  extension lemma for `𝒩_h ⊆ ℬ` and (E1);
* `caseC_atypical_mass`: `|{φ' ∈ Φ_𝒴(U') : φ'|_{V(𝒩_h)} ∉ 𝒯}| ≤ 2 √ε_r σ(U')`, summing the
  fibre bounds `fiberN_le_good` (over `𝒰 ∖ 𝒯`, at most `ε_r |𝒩_h|_G` copies) and
  `fiberN_le_minus` (outside `𝒰`, at most `ε_{r-1}^{1/4} |𝒩_h|_G` copies, `not_goodN_le`),
  with `10 ε_r / d_r^{Δ_cx^3} ≤ √ε_r` and `2 ε_{r-1}^{1/4} / ∏ d_i^{Δ_cx^2} ≤ √ε_r / 2`.
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

private lemma ball_target_eq {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (d : ℕ → ℝ) (s : ℕ) :
    (s : ℝ) ^ ((ballSet H U h).card - (nbrSet H U h).card) * ∏ i ∈ Finset.Icc 2 r,
        d i ^ (edgesIn (bdry H) i (ballSet H U h) - edgesIn (bdry H) i (nbrSet H U h)) =
      stepFactor r d s H U h := by
  unfold stepFactor
  rw [card_ballSet, Nat.add_sub_cancel_left, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [edgesIn_ball_sub H hh (Finset.mem_Icc.mp hi).1]

/-- **Few atypical copies of `𝒩_h`.** -/
lemma atyp_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    {εr : ℝ} (hextr : ExtendsAt cls G d s εr ((Δ * 2 ^ r) ^ 5))
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card) :
    ({f₀ | f₀ ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
        ¬ caseCTypical cls G ψ H d s εr U h f₀}.ncard : ℝ) ≤
      εr * ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) := by
  have hne : (nbrSet H U h).Nonempty := by
    rw [nbrSet_eq_layer_one]
    exact layer_nonempty hB.hψ hB.hdeg hB.hΔ U h hC le_rfl (by norm_num)
  have hT : 1 ≤ (nbrSet H U h).card := Finset.card_pos.mpr hne
  have hTS' : (nbrSet H U h).card < (ballSet H U h).card := by rw [card_ballSet]; omega
  have hcardN : (nbrSet H U h).card ≤ Δ * 2 ^ r := by
    have := card_layer_le hB.hψ hB.hdeg U h 1
    rw [← nbrSet_eq_layer_one, pow_one] at this
    exact this
  have hD2 : 2 ≤ Δ * 2 ^ r := le_trans hB.hΔ (Nat.le_mul_of_pos_right _ (by positivity))
  have hS : (ballSet H U h).card ≤ (Δ * 2 ^ r) ^ 5 := by
    rw [card_ballSet]
    have h1 : Δ * 2 ^ r + 1 ≤ (Δ * 2 ^ r) ^ 2 := by nlinarith
    have h2 : (Δ * 2 ^ r) ^ 2 ≤ (Δ * 2 ^ r) ^ 5 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have key := extendsAt_induced hextr (bdry_isComplex ψ H hB.hψ)
    (nbrSet_subset_ball H U h) hT hTS' hS
  rw [ball_target_eq hh d s] at key
  exact key

/-! ## Real arithmetic for the final constants -/

/-- `10 ε_r / d_r^{D} ≤ √ε_r` when `ε_r ≤ d_r^{2D} / 100`. -/
private lemma first_const {εr x : ℝ} (hε : 0 < εr) (hx : 0 < x) (hle : εr ≤ x ^ 2 / 100) :
    εr * (10 / x) ≤ Real.sqrt εr := by
  have hs : Real.sqrt εr ≤ x / 10 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsq : Real.sqrt εr * Real.sqrt εr = εr := Real.mul_self_sqrt hε.le
  have h0 : 0 ≤ Real.sqrt εr := Real.sqrt_nonneg _
  have : Real.sqrt εr * (10 / x) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hx]; linarith
  calc εr * (10 / x) = Real.sqrt εr * (Real.sqrt εr * (10 / x)) := by rw [← mul_assoc, hsq]
    _ ≤ Real.sqrt εr * 1 := mul_le_mul_of_nonneg_left this h0
    _ = Real.sqrt εr := mul_one _

/-- `√√(ε²/256 · P^{4K}) = (√ε/4) P^K` for `ε, P ≥ 0`. -/
private lemma sqrt_sqrt_eq {εr P : ℝ} (hε : 0 ≤ εr) (hP : 0 ≤ P) (K : ℕ) :
    Real.sqrt (Real.sqrt (εr ^ 2 / 256 * P ^ (4 * K))) = Real.sqrt εr / 4 * P ^ K := by
  have h1 : εr ^ 2 / 256 * P ^ (4 * K) = (εr / 16 * P ^ (2 * K)) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (by positivity)]
  have h2 : εr / 16 * P ^ (2 * K) = εr * (P ^ K / 4) ^ 2 := by ring
  rw [h2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- `2 √√ε_{r-1} / P^{D₂} ≤ √ε_r / 2` with `√√ε_{r-1} = (√ε_r/4) P^{2D₄+D₂}`, `0 < P ≤ 1`. -/
private lemma second_const {εr P : ℝ} (hε : 0 ≤ εr) (hP0 : 0 < P) (hP1 : P ≤ 1) (D2 D4 : ℕ) :
    Real.sqrt (Real.sqrt (εr ^ 2 / 256 * P ^ (4 * (2 * D4 + D2)))) * (2 / P ^ D2) ≤
      Real.sqrt εr / 2 := by
  rw [sqrt_sqrt_eq hε hP0.le, pow_add]
  have hpD2 : 0 < P ^ D2 := pow_pos hP0 _
  have hp4 : P ^ (2 * D4) ≤ 1 := pow_le_one₀ hP0.le hP1
  have h0 : 0 ≤ Real.sqrt εr := Real.sqrt_nonneg _
  have : Real.sqrt εr / 4 * (P ^ (2 * D4) * P ^ D2) * (2 / P ^ D2) =
      Real.sqrt εr / 2 * P ^ (2 * D4) := by
    field_simp; ring
  rw [this]
  nlinarith

/-! ## Counting -/

/-- `|{φ ∈ Bad : φ|_{V(𝒩_h)} = f₀}| ≤ |N_h →_𝒴 J_h|`. -/
private lemma bad_fiber_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {d : ℕ → ℝ} {s : ℕ} {εr : ℝ} (U : Finset (Fin m)) (h : Fin m)
    (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    ({φ | φ ∈ caseCBad cls G ψ H 𝒴 d s εr U h ∧
        resSub (nbrSet_subset_erase H U h) φ = f₀}.ncard : ℝ) ≤
      ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ) := by
  refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun φ hφ => ?_) (Set.toFinite _))
  obtain ⟨⟨h1, -⟩, h2⟩ := hφ
  exact ⟨h1, h2⟩

/-- **Atypical mass (hereditary CFKO 3-shell estimate).** In Case (c)
(`|𝒞| ≥ Δ_cx^5`), at most `2 √ε_r σ(U ∖ {h})` maps `φ' ∈ Φ_𝒴(U ∖ {h})` restrict outside
`𝒯`.  Uses the distance-3 shell `𝒩_h^*`, `ℱ` (distances 1–3), extension with error `ε_r`,
dense counting / dense extension with error `ε_{r-1}`, Markov, and telescoping (3.1)
(`sigma_telescopeC`) from `V(J_h^*)`, `V(J_h')`, `V(J_h^-)` to `U ∖ {h}`. -/
lemma caseC_atypical_mass {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    {εr εr1 : ℝ} (hεr : 0 < εr) (hεr1 : 0 < εr1)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hextr : ExtendsAt cls G d s εr ((Δ * 2 ^ r) ^ 5))
    (hdense : DenseAt cls G d s εr1 ((Δ * 2 ^ r) ^ 5))
    (hεr_le : εr ≤ d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100)
    (hεr1_def : εr1 = εr ^ 2 / 256 *
      (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)))
    (hs0 : 2 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 4 /
      (Real.sqrt εr1 * ∏ i ∈ Finset.Icc 2 r, d i ^ (2 * (Δ * 2 ^ r) ^ 4)) ≤ s)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) :
    ((caseCBad cls G ψ H 𝒴 d s εr U h).ncard : ℝ) ≤
      2 * Real.sqrt εr * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) := by
  set Cop := Copies r cls G ψ (bdry H) (nbrSet H U h) with hCop
  set NG : ℝ := (Cop.ncard : ℝ) with hNG
  set σ : ℝ := (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) with hσ
  set D := Δ * 2 ^ r with hD
  set a : ℝ := 10 / d r ^ (D ^ 3) with ha
  set b : ℝ := 2 / (∏ i ∈ Finset.Icc 2 r, d i ^ (D ^ 2)) with hb
  set ρ := resSub (N := N) (nbrSet_subset_erase H U h) with hρ
  set A : Finset ({x // x ∈ nbrSet H U h} → Fin N) := Finset.univ.filter
    (fun f₀ => f₀ ∈ Cop ∧ ¬ caseCTypical cls G ψ H d s εr U h f₀) with hA
  set Ag := A.filter (· ∈ goodN cls G ψ H d s εr1 U h) with hAg
  set An := A.filter (· ∉ goodN cls G ψ H d s εr1 U h) with hAn
  have hσ0 : 0 ≤ σ := Nat.cast_nonneg _
  have hdr : 0 < d r ∧ d r ≤ 1 := hB.hd r (by have := hB.hr; omega) le_rfl
  -- every bad map restricts to an atypical copy
  have hmapA : ∀ φ ∈ caseCBad cls G ψ H 𝒴 d s εr U h, ρ φ ∈ A := by
    intro φ hφ
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨resSub_mem_copies (nbrSet_subset_erase H U h) hφ.1.1, hφ.2⟩
  have hsum := ncard_le_sum_fiber (caseCBad cls G ψ H 𝒴 d s εr U h) ρ A hmapA
  -- cardinalities of `A`, `Ag`, `An`
  have hAcard : (A.card : ℝ) ≤ εr * NG := by
    have h1 := atyp_le hB hextr U h hh hC
    have hco : ((A : Set _) ) = {f₀ | f₀ ∈ Cop ∧ ¬ caseCTypical cls G ψ H d s εr U h f₀} := by
      ext f₀; simp [hA]
    rw [← Set.ncard_coe_finset, hco]; exact h1
  have hAncard : (An.card : ℝ) ≤ Real.sqrt (Real.sqrt εr1) * NG := by
    have h1 := not_goodN_le hB hcnt hεr hdense hεr_le hεr1_def hs0 U h hh hC
    have hsub : (An : Set _) ⊆
        {f₀ | f₀ ∈ Cop ∧ f₀ ∉ goodN cls G ψ H d s εr1 U h} := by
      intro f₀ hf
      rw [Finset.mem_coe, hAn, Finset.mem_filter, hA, Finset.mem_filter] at hf
      exact ⟨hf.1.2.1, hf.2⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact le_trans (by exact_mod_cast this) h1
  -- `NG = 0` forces `A = ∅`
  rcases (Nat.cast_nonneg Cop.ncard : (0:ℝ) ≤ NG).lt_or_eq with hNGpos | hNG0
  swap
  · have hAe : A.card = 0 := by
      have hz : εr * NG = 0 := by rw [hNG, ← hNG0, mul_zero]
      have : (A.card : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [Finset.card_eq_zero] at hAe
    rw [hAe, Finset.sum_empty] at hsum
    have h2 : 0 ≤ 2 * Real.sqrt εr * σ := by positivity
    linarith
  -- fibre bounds
  have hfib : ∀ f₀ ∈ A, ({φ | φ ∈ caseCBad cls G ψ H 𝒴 d s εr U h ∧ ρ φ = f₀}.ncard : ℝ) ≤
      (if f₀ ∈ goodN cls G ψ H d s εr1 U h then a else b) * σ / NG := by
    intro f₀ _
    rw [le_div_iff₀ hNGpos]
    refine le_trans (mul_le_mul_of_nonneg_right (bad_fiber_le U h f₀) hNGpos.le) ?_
    split_ifs with hg
    · exact fiberN_le_good hB hcnt hεr hεr_le hεr1_def U h hh hC IH f₀ hg
    · exact fiberN_le_minus hB hcnt U h hh IH f₀
  have hsum2 := le_trans hsum (Finset.sum_le_sum hfib)
  rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ goodN cls G ψ H d s εr1 U h)] at hsum2
  have hs1 : ∑ f₀ ∈ A.filter (· ∈ goodN cls G ψ H d s εr1 U h),
      (if f₀ ∈ goodN cls G ψ H d s εr1 U h then a else b) * σ / NG = Ag.card * (a * σ / NG) := by
    rw [Finset.sum_congr rfl (g := fun _ => a * σ / NG)
        (fun f₀ hf => by simp [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ f₀ ∈ A.filter (fun f₀ => ¬ f₀ ∈ goodN cls G ψ H d s εr1 U h),
      (if f₀ ∈ goodN cls G ψ H d s εr1 U h then a else b) * σ / NG = An.card * (b * σ / NG) := by
    rw [Finset.sum_congr rfl (g := fun _ => b * σ / NG)
        (fun f₀ hf => by simp [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hs1, hs2] at hsum2
  -- `Ag.card ≤ A.card ≤ εr NG`
  have hAg : (Ag.card : ℝ) ≤ εr * NG :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) hAcard
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (by norm_num) (pow_nonneg hdr.1.le _)
  have hP : ∏ i ∈ Finset.Icc 2 r, d i ^ (D ^ 2) = (∏ i ∈ Finset.Icc 2 r, d i) ^ (D ^ 2) :=
    Finset.prod_pow _ _ _
  have hP0 : 0 < ∏ i ∈ Finset.Icc 2 r, d i :=
    Finset.prod_pos fun i hi => (hB.hd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1
  have hP1 : ∏ i ∈ Finset.Icc 2 r, d i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (hB.hd i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2).1.le) fun i hi =>
        (hB.hd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2
  have hb0 : 0 ≤ b := by rw [hb, hP]; exact div_nonneg (by norm_num) (pow_nonneg hP0.le _)
  -- the two constants
  have hc1 : εr * a ≤ Real.sqrt εr := by
    rw [ha]
    refine first_const hεr (pow_pos hdr.1 _) ?_
    rw [← pow_mul, mul_comm]; exact hεr_le
  have hc2 : Real.sqrt (Real.sqrt εr1) * b ≤ Real.sqrt εr / 2 := by
    rw [hb, hP, hεr1_def]
    exact second_const hεr.le hP0 hP1 _ _
  -- assemble
  have hT1 : (Ag.card : ℝ) * (a * σ / NG) ≤ Real.sqrt εr * σ := by
    have : (Ag.card : ℝ) * (a * σ / NG) ≤ εr * NG * (a * σ / NG) :=
      mul_le_mul_of_nonneg_right hAg (by positivity)
    have e : εr * NG * (a * σ / NG) = εr * a * σ := by
      rw [mul_div_assoc', show εr * NG * (a * σ) = NG * (εr * a * σ) by ring]
      exact mul_div_cancel_left₀ _ hNGpos.ne'
    rw [e] at this
    nlinarith
  have hT2 : (An.card : ℝ) * (b * σ / NG) ≤ Real.sqrt εr / 2 * σ := by
    have : (An.card : ℝ) * (b * σ / NG) ≤ Real.sqrt (Real.sqrt εr1) * NG * (b * σ / NG) :=
      mul_le_mul_of_nonneg_right hAncard (by positivity)
    have e : Real.sqrt (Real.sqrt εr1) * NG * (b * σ / NG) =
        Real.sqrt (Real.sqrt εr1) * b * σ := by
      rw [mul_div_assoc', show Real.sqrt (Real.sqrt εr1) * NG * (b * σ) =
        NG * (Real.sqrt (Real.sqrt εr1) * b * σ) by ring]
      exact mul_div_cancel_left₀ _ hNGpos.ne'
    rw [e] at this
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt εr := Real.sqrt_nonneg _
  have hfin : Real.sqrt εr * σ + Real.sqrt εr / 2 * σ ≤ 2 * Real.sqrt εr * σ := by
    nlinarith
  linarith

end CubicSize
