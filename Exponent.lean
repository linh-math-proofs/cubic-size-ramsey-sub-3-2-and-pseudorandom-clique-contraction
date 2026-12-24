module

public import Prelims
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Exponent: `K n^{16/11} (log n)^2 ≤ n^{3/2 - 1/44}` eventually

Exponent bookkeeping for Corollary 1.2(1): `16/11 = 64/44 < 65/44 = 3/2 - 1/44`, and
`K (log n)^2 = o(n^{1/44})`.
-/

namespace CubicSize

/-- For every `K`, eventually `K n^{16/11} (log n)^2 ≤ n^{3/2 - 1/44}`. -/
theorem exponent_bound (K : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    K * (n : ℝ) ^ ((16 : ℝ) / 11) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / 44) := by
  have hlo := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 44 by norm_num)
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have hb := hlo.bound hc
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      0 < x ∧ ‖Real.log x ^ (2 : ℝ)‖ ≤ 1 / (|K| + 1) * ‖x ^ ((1 : ℝ) / 44)‖ :=
    (Filter.eventually_gt_atTop 0).and hb
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hpos, hle⟩ := hn₀ n hn
  set x : ℝ := (n : ℝ)
  have h2 : Real.log x ^ (2 : ℝ) = Real.log x ^ 2 := Real.rpow_two _
  rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hle
  have hsq : 0 ≤ Real.log x ^ 2 := sq_nonneg _
  have hA : 0 ≤ x ^ ((1 : ℝ) / 44) := Real.rpow_nonneg hpos.le _
  have hK1 : 0 < |K| + 1 := by positivity
  have key : K * Real.log x ^ 2 ≤ x ^ ((1 : ℝ) / 44) := by
    have h1 : K * Real.log x ^ 2 ≤ |K| * Real.log x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hsq
    have h3 : |K| * Real.log x ^ 2 ≤ |K| * (1 / (|K| + 1) * x ^ ((1 : ℝ) / 44)) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg K)
    have h4 : |K| * (1 / (|K| + 1) * x ^ ((1 : ℝ) / 44)) ≤ x ^ ((1 : ℝ) / 44) := by
      rw [← mul_assoc, mul_one_div]
      have : |K| / (|K| + 1) ≤ 1 := (div_le_one hK1).2 (by linarith)
      calc |K| / (|K| + 1) * x ^ ((1 : ℝ) / 44) ≤ 1 * x ^ ((1 : ℝ) / 44) :=
            mul_le_mul_of_nonneg_right this hA
        _ = _ := one_mul _
    linarith
  have hsplit : x ^ ((3 : ℝ) / 2 - 1 / 44) = x ^ ((16 : ℝ) / 11) * x ^ ((1 : ℝ) / 44) := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [hsplit]
  have hB : 0 ≤ x ^ ((16 : ℝ) / 11) := Real.rpow_nonneg hpos.le _
  calc K * x ^ ((16 : ℝ) / 11) * Real.log x ^ 2
      = x ^ ((16 : ℝ) / 11) * (K * Real.log x ^ 2) := by ring
    _ ≤ x ^ ((16 : ℝ) / 11) * x ^ ((1 : ℝ) / 44) := mul_le_mul_of_nonneg_left key hB

end CubicSize
