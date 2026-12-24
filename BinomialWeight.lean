module

public import Prelims

@[expose] public section

/-! # BinomialWeight: the binomial random subset as a finite weighted sum (Lemma 5.1(3))

The `p`-random subset `𝒜` of a finite set `S` (each element kept independently with probability
`p`) is encoded by the weights `bw p S A = p^{|A|} (1-p)^{|S|-|A|}` on `A ⊆ S`, which sum to `1`
(`sum_bw`).  The probability of `{A₀ ⊆ 𝒜 ⊆ B}` is `p^{|A₀|}(1-p)^{|S|-|B|}`
(`sum_bw_interval`), and `E|𝒜| = p|S|` (`sum_bw_card`, for Markov's inequality).
`binom_tail_sum` is Lemma 5.1(3) of the source proof.
-/

namespace CubicSize

open Finset

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

/-- The binomial weight of `A` as a realization of the `p`-random subset of `S`. -/
def bw (p : ℝ) (S A : Finset α) : ℝ := p ^ A.card * (1 - p) ^ (S.card - A.card)

lemma bw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S A : Finset α) : 0 ≤ bw p S A := by
  unfold bw
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Total weight `1`. -/
lemma sum_bw (p : ℝ) (S : Finset α) : ∑ A ∈ S.powerset, bw p S A = 1 := by
  unfold bw
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

/-- `Pr(A₀ ⊆ 𝒜 ⊆ B) = p^{|A₀|} (1-p)^{|S| - |B|}` for `A₀ ⊆ B ⊆ S`. -/
lemma sum_bw_interval (p : ℝ) (S A₀ B : Finset α) (h0 : A₀ ⊆ B) (hB : B ⊆ S) :
    ∑ A ∈ S.powerset.filter (fun A => A₀ ⊆ A ∧ A ⊆ B), bw p S A =
      p ^ A₀.card * (1 - p) ^ (S.card - B.card) := by
  have hdisj : ∀ T ∈ (B \ A₀).powerset, Disjoint A₀ T := fun T hT =>
    Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) Finset.disjoint_sdiff
  have hcardBA : (B \ A₀).card = B.card - A₀.card := Finset.card_sdiff_of_subset h0
  have hA0B := Finset.card_le_card h0
  have hBS := Finset.card_le_card hB
  calc ∑ A ∈ S.powerset.filter (fun A => A₀ ⊆ A ∧ A ⊆ B), bw p S A
      = ∑ T ∈ (B \ A₀).powerset, bw p S (A₀ ∪ T) := by
        refine Finset.sum_nbij' (fun A => A \ A₀) (fun T => A₀ ∪ T) ?_ ?_ ?_ ?_ ?_
        · intro A hA
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
            Set.mem_ofPred_eq] at hA
          simp only [Finset.coe_powerset, Finset.mem_coe, Finset.mem_powerset, Set.mem_preimage,
            Set.mem_powerset_iff, Finset.coe_subset]
          exact Finset.sdiff_subset_sdiff hA.2.2 le_rfl
        · intro T hT
          simp only [Finset.coe_powerset, Finset.mem_coe, Finset.mem_powerset, Set.mem_preimage,
            Set.mem_powerset_iff, Finset.coe_subset] at hT
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
            Set.mem_ofPred_eq]
          have hTB : T ⊆ B := hT.trans Finset.sdiff_subset
          exact ⟨(Finset.union_subset h0 hTB).trans hB, Finset.subset_union_left,
            Finset.union_subset h0 hTB⟩
        · intro A hA
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
            Set.mem_ofPred_eq] at hA
          exact Finset.union_sdiff_of_subset hA.2.1
        · intro T hT
          simp only [Finset.coe_powerset, Finset.mem_coe, Finset.mem_powerset, Set.mem_preimage,
            Set.mem_powerset_iff, Finset.coe_subset] at hT
          exact Finset.union_sdiff_cancel_left
            (Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff)
        · intro A hA
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
            Set.mem_ofPred_eq] at hA
          rw [Finset.union_sdiff_of_subset hA.2.1]
    _ = ∑ T ∈ (B \ A₀).powerset,
          p ^ A₀.card * (1 - p) ^ (S.card - B.card) *
            (p ^ T.card * (1 - p) ^ ((B \ A₀).card - T.card)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTc : T.card ≤ (B \ A₀).card :=
          Finset.card_le_card (Finset.mem_powerset.mp hT)
        unfold bw
        rw [Finset.card_union_of_disjoint (hdisj T hT)]
        have : S.card - (A₀.card + T.card) =
            (S.card - B.card) + ((B \ A₀).card - T.card) := by omega
        rw [this, pow_add, pow_add]
        ring
    _ = p ^ A₀.card * (1 - p) ^ (S.card - B.card) := by
        rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
        simp

/-- `E|𝒜| = p |S|`. -/
lemma sum_bw_card (p : ℝ) (S : Finset α) :
    ∑ A ∈ S.powerset, bw p S A * A.card = p * S.card := by
  have hx : ∀ x ∈ S, ∑ A ∈ S.powerset.filter (fun A => {x} ⊆ A ∧ A ⊆ S), bw p S A = p := by
    intro x hx
    rw [sum_bw_interval p S {x} S (Finset.singleton_subset_iff.mpr hx) le_rfl]
    simp
  calc ∑ A ∈ S.powerset, bw p S A * A.card
      = ∑ A ∈ S.powerset, ∑ x ∈ S, if x ∈ A then bw p S A else 0 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hA)]
    _ = ∑ x ∈ S, ∑ A ∈ S.powerset, if x ∈ A then bw p S A else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, p := by
        refine Finset.sum_congr rfl fun x hxS => ?_
        rw [← Finset.sum_filter]
        refine Eq.trans ?_ (hx x hxS)
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
        tauto
    _ = p * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Lemma 5.1(3).** For `M ≥ 1`, `p > 0`, `a ≥ 2`, `β ∈ (0, 1)` and `m = ⌊β M p⌋`,
`∑_{ℓ=0}^m C(M, ℓ) (a p)^ℓ ≤ exp(β ln(e² a / β) M p)`. -/
lemma binom_tail_sum (M : ℕ) (hM : 1 ≤ M) (p a β : ℝ) (hp : 0 < p) (ha : 2 ≤ a)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∑ ℓ ∈ range (⌊β * M * p⌋₊ + 1), (M.choose ℓ : ℝ) * (a * p) ^ ℓ ≤
      Real.exp (β * Real.log (Real.exp 2 * a / β) * M * p) := by
  -- Exponential tilting: for `ℓ ≤ m` and `t = β / a ∈ (0, 1)`, `y^ℓ ≤ t^{-m} (t y)^ℓ`.
  set x : ℝ := β * M * p with hxdef
  set m : ℕ := ⌊x⌋₊
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hx0 : 0 < x := by positivity
  have ha0 : 0 < a := by linarith
  have hab : 1 ≤ a / β := by rw [le_div_iff₀ hβ0]; linarith
  have hlog : 0 ≤ Real.log (a / β) := Real.log_nonneg hab
  set t : ℝ := β / a
  have ht0 : 0 < t := by positivity
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hterm : ∀ ℓ ∈ range (m + 1), (M.choose ℓ : ℝ) * (a * p) ^ ℓ ≤
      (a / β) ^ m * ((M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ) := by
    intro ℓ hℓ
    have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hpow : (a / β) ^ ℓ ≤ (a / β) ^ m := pow_le_pow_right₀ hab hℓm
    have hinv : (a / β) * t = 1 := by
      simp only [t]; field_simp
    have : (a * p) ^ ℓ = (a / β) ^ ℓ * (t * (a * p)) ^ ℓ := by
      rw [← mul_pow, ← mul_assoc, hinv, one_mul]
    rw [this]
    have hc : (0 : ℝ) ≤ (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ := by positivity
    nlinarith
  have hbin : ∑ ℓ ∈ range (m + 1), (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ ≤
      (1 + t * (a * p)) ^ M := by
    have hz : 0 ≤ t * (a * p) := by positivity
    set K := max (m + 1) (M + 1)
    have h1 : ∑ ℓ ∈ range (m + 1), (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ ≤
        ∑ ℓ ∈ range K, (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (le_max_left _ _)) fun _ _ _ => by positivity
    have h2 : ∑ ℓ ∈ range K, (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ =
        ∑ ℓ ∈ range (M + 1), (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) ?_
      intro ℓ _ hℓ
      have : M < ℓ := by simpa using hℓ
      simp [Nat.choose_eq_zero_of_lt this]
    have h3 : (1 + t * (a * p)) ^ M =
        ∑ ℓ ∈ range (M + 1), (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [h3, ← h2]; exact h1
  have htx : t * (a * p) * M = x := by
    simp only [t, hxdef]; field_simp
  have hexp : (1 + t * (a * p)) ^ M ≤ Real.exp x := by
    rw [← htx, mul_comm _ (M : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t * (a * p))]) M
  have hpowm : (a / β) ^ m ≤ Real.exp (x * Real.log (a / β)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (a / β) ^ m), Real.log_pow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmx hlog)
  have hlogeq : Real.log (Real.exp 2 * a / β) = 2 + Real.log (a / β) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp]
  calc ∑ ℓ ∈ range (m + 1), (M.choose ℓ : ℝ) * (a * p) ^ ℓ
      ≤ ∑ ℓ ∈ range (m + 1), (a / β) ^ m * ((M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ) :=
        Finset.sum_le_sum hterm
    _ = (a / β) ^ m * ∑ ℓ ∈ range (m + 1), (M.choose ℓ : ℝ) * (t * (a * p)) ^ ℓ := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (x * Real.log (a / β)) * Real.exp x :=
        mul_le_mul hpowm (hbin.trans hexp) (Finset.sum_nonneg fun _ _ => by positivity)
          (by positivity)
    _ = Real.exp (x * (1 + Real.log (a / β))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (β * Real.log (Real.exp 2 * a / β) * M * p) := by
        apply Real.exp_le_exp.mpr
        rw [hlogeq]
        have : β * (2 + Real.log (a / β)) * M * p = x * (2 + Real.log (a / β)) := by
          rw [hxdef]; ring
        rw [this]
        nlinarith

end CubicSize
