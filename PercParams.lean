module

public import BinomialWeight
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # PercParams: asymptotic choice of `N` and `p` (Section 5.2)

Section 5.2 of the source proof, with explicit constants.  Put `a = 2^t C(q,16)`,
`B = t C N^{16/11} (log N)^2`, `N = (22C+1) n`, `μ = 2 (B log(4a) + 1)` and `p = μ / C(N,q)`.

* `sum_le_half`: `C(M,ℓ)(ap)^ℓ ≤ (4a)^ℓ (μ/4)^ℓ/ℓ!` and `(1-p)^{M - ⌊M/4⌋} ≤ e^{-3μ/4}`, so the
  first-moment sum over `ℓ ≤ B` is at most `(4a)^B e^{μ/4} e^{-3μ/4} = e^{-1} < 1/2`.
* `eventually_mu_lt`, `sq_div_four_le_choose`: `μ = O(N^{16/11}(log N)^2) = o(N^2)` and
  `C(N,q) ≥ N^2/4`, so `p < 1` for large `n`.
* `size_le`: `C(q,2) · 4μ ≤ K n^{16/11} (log n)^2` using `log N ≤ 2 log n`.
-/

namespace CubicSize
open Finset

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  have hpos := Real.exp_pos (-1)
  have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith

private lemma tail_factor_le (M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ (M - M / 4) ≤ Real.exp (-(3 * (p * M) / 4)) := by
  have h1 : (1 - p) ^ (M - M / 4) ≤ Real.exp (-p) ^ (M - M / 4) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (3 * (M : ℝ) / 4) ≤ ((M - M / 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self _ _)]
    have := Nat.cast_div_le (α := ℝ) (m := M) (n := 4)
    push_cast at this ⊢
    linarith
  nlinarith

private lemma term_le (M ℓ L : ℕ) (hℓ : ℓ ≤ L) (hM : 0 < M) (a μ p : ℝ) (ha : 1 ≤ a)
    (hμ : 0 ≤ μ) (hp : p = μ / M) (hp1 : p ≤ 1) :
    (M.choose ℓ : ℝ) * (a * p) ^ ℓ * (1 - p) ^ (M - M / 4) ≤
      (4 * a) ^ L * Real.exp (-(3 * μ / 4)) * ((μ / 4) ^ ℓ / ℓ.factorial) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hpm : p * M = μ := by rw [hp]; field_simp
  have hE := tail_factor_le M p hp0 hp1
  rw [hpm] at hE
  have hE0 : 0 ≤ (1 - p) ^ (M - M / 4) := pow_nonneg (by linarith) _
  have hc := Nat.choose_le_pow_div (α := ℝ) ℓ M
  have hap : 0 ≤ (a * p) ^ ℓ := pow_nonneg (by positivity) _
  have hpow : (4 * a) ^ ℓ ≤ (4 * a) ^ L := pow_le_pow_right₀ (by linarith) hℓ
  have key : ((M : ℝ) ^ ℓ / ℓ.factorial) * (a * p) ^ ℓ = (4 * a) ^ ℓ * ((μ / 4) ^ ℓ / ℓ.factorial) := by
    calc ((M : ℝ) ^ ℓ / ℓ.factorial) * (a * p) ^ ℓ = ((M : ℝ) * (a * p)) ^ ℓ / ℓ.factorial := by
          rw [mul_pow]; ring
      _ = (4 * a * (μ / 4)) ^ ℓ / ℓ.factorial := by rw [← hpm]; congr 2; ring
      _ = _ := by rw [mul_pow]; ring
  calc (M.choose ℓ : ℝ) * (a * p) ^ ℓ * (1 - p) ^ (M - M / 4)
      ≤ ((M : ℝ) ^ ℓ / ℓ.factorial) * (a * p) ^ ℓ * Real.exp (-(3 * μ / 4)) := by
        gcongr
    _ = (4 * a) ^ ℓ * ((μ / 4) ^ ℓ / ℓ.factorial) * Real.exp (-(3 * μ / 4)) := by rw [key]
    _ ≤ (4 * a) ^ L * ((μ / 4) ^ ℓ / ℓ.factorial) * Real.exp (-(3 * μ / 4)) := by gcongr
    _ = _ := by ring

/-- First-moment sum bound for the explicit choice `μ = 2 (B log(4a) + 1)`. -/
private lemma sum_le_half (M : ℕ) (hM : 0 < M) (a B μ p : ℝ) (ha : 1 ≤ a) (hB : 0 ≤ B)
    (hμ : μ = 2 * (B * Real.log (4 * a) + 1)) (hp : p = μ / M) (hp1 : p ≤ 1) :
    ∑ ℓ ∈ range (⌊B⌋₊ + 1), (M.choose ℓ : ℝ) * (a * p) ^ ℓ * (1 - p) ^ (M - M / 4) ≤ 1 / 2 := by
  have hlog : 0 ≤ Real.log (4 * a) := Real.log_nonneg (by linarith)
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  set L := ⌊B⌋₊
  calc _ ≤ ∑ ℓ ∈ range (L + 1), (4 * a) ^ L * Real.exp (-(3 * μ / 4)) * ((μ / 4) ^ ℓ / ℓ.factorial) := by
        apply sum_le_sum
        intro ℓ hℓ
        exact term_le M ℓ L (Nat.lt_succ_iff.mp (mem_range.mp hℓ)) hM a μ p ha hμ0 hp hp1
    _ = (4 * a) ^ L * Real.exp (-(3 * μ / 4)) * ∑ ℓ ∈ range (L + 1), ((μ / 4) ^ ℓ / ℓ.factorial) := by
        rw [mul_sum]
    _ ≤ (4 * a) ^ L * Real.exp (-(3 * μ / 4)) * Real.exp (μ / 4) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _
    _ ≤ Real.exp (B * Real.log (4 * a)) * Real.exp (-(3 * μ / 4)) * Real.exp (μ / 4) := by
        gcongr
        rw [← Real.exp_log (show (0:ℝ) < 4 * a by linarith), ← Real.exp_nat_mul, Real.log_exp]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (Nat.floor_le hB) hlog
    _ = Real.exp (-1) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hμ]; ring
    _ ≤ 1 / 2 := exp_neg_one_lt_half.le


private lemma choose_two_le_choose (N : ℕ) :
    ∀ q, 2 ≤ q → q ≤ N / 2 → N.choose 2 ≤ N.choose q := by
  intro q h2
  induction q, h2 using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hk1
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma sq_div_four_le_choose (N q : ℕ) (hq : 2 ≤ q) (hN : 2 * q ≤ N) :
    (N : ℝ) ^ 2 / 4 ≤ N.choose q := by
  have h1 : N.choose 2 ≤ N.choose q := choose_two_le_choose N q hq (by omega)
  have h2 := Nat.pow_le_choose (α := ℝ) 2 N
  have hc : ((N + 1 - 2 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at h2
  have h1' : (N.choose 2 : ℝ) ≤ N.choose q := by exact_mod_cast h1
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h2
  norm_num at h2
  nlinarith

private lemma isLittleO_main :
    (fun x : ℝ => x ^ ((16 : ℝ) / 11) * Real.log x ^ 2) =o[Filter.atTop] (fun x : ℝ => x ^ 2) := by
  have h := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 6 / 11 by norm_num)
  have h2 := (Asymptotics.isBigO_refl (fun x : ℝ => x ^ ((16 : ℝ) / 11)) Filter.atTop).mul_isLittleO h
  refine (h2.congr_left (fun x => by simp only [Real.rpow_two])).congr' (Filter.EventuallyEq.rfl) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx]; norm_num

private lemma eventually_mu_lt (β : ℝ) (hβ : 0 ≤ β) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * (β * (x ^ ((16 : ℝ) / 11) * Real.log x ^ 2) + 1) < x ^ 2 / 4 := by
  have hε : (0 : ℝ) < 1 / (16 * (β + 1)) := by positivity
  filter_upwards [isLittleO_main.def hε, Filter.eventually_ge_atTop 5] with x hx h5
  have hx0 : 0 ≤ x := by linarith
  have hf0 : 0 ≤ x ^ ((16 : ℝ) / 11) * Real.log x ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg (sq_nonneg x)] at hx
  have hb : β * (x ^ ((16 : ℝ) / 11) * Real.log x ^ 2) ≤ β * (1 / (16 * (β + 1)) * x ^ 2) :=
    mul_le_mul_of_nonneg_left hx hβ
  have hb2 : β * (1 / (16 * (β + 1)) * x ^ 2) ≤ x ^ 2 / 16 := by
    rw [show β * (1 / (16 * (β + 1)) * x ^ 2) = (β / (β + 1)) * (x ^ 2 / 16) by field_simp]
    have : β / (β + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [sq_nonneg x]
  nlinarith

private lemma one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Size bound: `C(q,2) · 4μ ≤ K n^{16/11}(log n)^2` for `N = c₁ n`, `c₁ ≤ n`, `3 ≤ n`. -/
private lemma size_le (c₁ n : ℕ) (hc : 1 ≤ c₁) (hcn : c₁ ≤ n) (hn : 3 ≤ n) (Q β : ℝ) (hQ : 0 ≤ Q)
    (hβ : 0 ≤ β) :
    Q * (4 * (2 * (β * (((c₁ * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) * Real.log ((c₁ * n : ℕ) : ℝ) ^ 2) + 1)))
      ≤ (Q * 8 * (β * (c₁ : ℝ) ^ ((16 : ℝ) / 11) * 4 + 1)) * (n : ℝ) ^ ((16 : ℝ) / 11) *
        Real.log n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hX : ((c₁ * n : ℕ) : ℝ) = (c₁ : ℝ) * n := by push_cast; ring
  rw [hX]
  have hrp : ((c₁ : ℝ) * n) ^ ((16 : ℝ) / 11) = (c₁ : ℝ) ^ ((16 : ℝ) / 11) * (n : ℝ) ^ ((16 : ℝ) / 11) :=
    Real.mul_rpow (by positivity) (by positivity)
  rw [hrp]
  have hl1 : 1 ≤ Real.log n := one_le_log hn
  have hlogX0 : 0 ≤ Real.log ((c₁ : ℝ) * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith)
  have hlogX : Real.log ((c₁ : ℝ) * n) ≤ 2 * Real.log n := by
    rw [← Real.log_rpow hn0]
    apply Real.log_le_log (by positivity)
    have : (c₁ : ℝ) ≤ n := by exact_mod_cast hcn
    rw [show (n : ℝ) ^ (2 : ℝ) = n * n by rw [Real.rpow_two]; ring]
    nlinarith
  have hsq : Real.log ((c₁ : ℝ) * n) ^ 2 ≤ 4 * Real.log n ^ 2 := by nlinarith
  have hnp : 1 ≤ (n : ℝ) ^ ((16 : ℝ) / 11) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hone : 1 ≤ (n : ℝ) ^ ((16 : ℝ) / 11) * Real.log n ^ 2 := by nlinarith
  have hc0 : 0 ≤ (c₁ : ℝ) ^ ((16 : ℝ) / 11) := by positivity
  have hnp0 : 0 ≤ (n : ℝ) ^ ((16 : ℝ) / 11) := by positivity
  have hmain : β * ((c₁ : ℝ) ^ ((16 : ℝ) / 11) * (n : ℝ) ^ ((16 : ℝ) / 11) * Real.log ((c₁ : ℝ) * n) ^ 2)
      ≤ β * (c₁ : ℝ) ^ ((16 : ℝ) / 11) * 4 * ((n : ℝ) ^ ((16 : ℝ) / 11) * Real.log n ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg hβ hc0) hnp0)
    nlinarith
  have hQ8 : 0 ≤ Q * 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmain hQ8, mul_le_mul_of_nonneg_left hone hQ8]


/-! ## Asymptotic choice of parameters -/

/-- **Parameters.**  For `μ = C(N,q) p ≍ C' N^{16/11}(log N)^2` with `N ≍ C₀ n`: the
first-moment sum is `≤ exp(μ/4) exp(-3μ/4) ≤ 1/2` (`binom_tail_sum`, `1 - p ≤ e^{-p}`), and
`C(q,2) · 4μ ≤ K n^{16/11} (log n)^2`. -/
lemma params_exist (t q C N₁ : ℕ) (ht : 1 ≤ t) (hq : 16 ≤ q) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ (N : ℕ) (p : ℝ),
      C * (22 * n) ≤ N ∧ N₁ ≤ N ∧ q ≤ N ∧ 0 < p ∧ p < 1 ∧
      ∑ ℓ ∈ range (⌊t * (C * (N : ℝ) ^ ((16 : ℝ) - 1 / (11 / 160)) * (Real.log N) ^ 2)⌋₊ + 1),
        ((N.choose q).choose ℓ : ℝ) * ((2 ^ t * q.choose 16 : ℝ) * p) ^ ℓ *
          (1 - p) ^ (N.choose q - N.choose q / 4) ≤ 1 / 2 ∧
      (q.choose 2 : ℝ) * (4 * (p * N.choose q)) ≤
        K * (n : ℝ) ^ ((16 : ℝ) / 11) * (Real.log n) ^ 2 := by
  have he : (16 : ℝ) - 1 / (11 / 160) = 16 / 11 := by norm_num
  rw [he]
  have ha : (1 : ℝ) ≤ (2 ^ t * q.choose 16 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ q.choose 16 := by exact_mod_cast Nat.choose_pos hq
    nlinarith
  have hlam : 0 ≤ Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) := Real.log_nonneg (by linarith)
  have hβ : 0 ≤ (t : ℝ) * C * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (eventually_mu_lt _ hβ)
  have hQ : (1 : ℝ) ≤ q.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨(q.choose 2 : ℝ) * 8 * ((t : ℝ) * C * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) *
      ((22 * C + 1 : ℕ) : ℝ) ^ ((16 : ℝ) / 11) * 4 + 1), by positivity,
      N₁ + 2 * q + (22 * C + 1) + 3 + ⌈X₀⌉₊, ?_⟩
  intro n hn
  have hNn : n ≤ (22 * C + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  have hMpos : 0 < ((22 * C + 1) * n).choose q := Nat.choose_pos (by omega)
  have hMr : (0 : ℝ) < (((22 * C + 1) * n).choose q : ℕ) := by exact_mod_cast hMpos
  have hBnn : 0 ≤ (t : ℝ) * (C * (((22 * C + 1) * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) *
      Real.log (((22 * C + 1) * n : ℕ) : ℝ) ^ 2) := by positivity
  have hμeq : 2 * ((t : ℝ) * (C * (((22 * C + 1) * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) *
      Real.log (((22 * C + 1) * n : ℕ) : ℝ) ^ 2) * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) + 1) =
      2 * ((t : ℝ) * C * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) *
        ((((22 * C + 1) * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) *
          Real.log (((22 * C + 1) * n : ℕ) : ℝ) ^ 2) + 1) := by ring
  have hXge : X₀ ≤ (((22 * C + 1) * n : ℕ) : ℝ) := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ (((22 * C + 1) * n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hμlt := hX₀ _ hXge
  have hsq := sq_div_four_le_choose ((22 * C + 1) * n) q (by omega) (by omega)
  have hμ0 : 0 < 2 * ((t : ℝ) * (C * (((22 * C + 1) * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) *
      Real.log (((22 * C + 1) * n : ℕ) : ℝ) ^ 2) * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) + 1) := by
    positivity
  refine ⟨(22 * C + 1) * n, (2 * ((t : ℝ) * (C * (((22 * C + 1) * n : ℕ) : ℝ) ^ ((16 : ℝ) / 11) *
      Real.log (((22 * C + 1) * n : ℕ) : ℝ) ^ 2) * Real.log (4 * (2 ^ t * q.choose 16 : ℝ)) + 1)) /
      (((22 * C + 1) * n).choose q : ℕ), by nlinarith, by omega, by omega, div_pos hμ0 hMr, ?_, ?_, ?_⟩
  · rw [div_lt_one hMr]; linarith
  · exact sum_le_half _ hMpos _ _ _ _ ha hBnn rfl rfl
      (by rw [div_le_one hMr]; linarith)
  · rw [div_mul_cancel₀ _ hMr.ne', hμeq]
    exact size_le (22 * C + 1) n (by omega) (by omega) (by omega) _ _ (by linarith) hβ

end CubicSize
