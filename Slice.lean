module

public import Prelims
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-! # Slice: Hoeffding slicing of a regular top level to an exact density (Theorem 3.2, Step 2)

Theorem 3.2, Step 2 (last paragraph) of the source proof.  If `X ⊆ K_j(P)` is
`(d₀, δ₀, r_reg)`-regular w.r.t. the `(j-1)`-graph `P`, retaining every edge of `X` independently
with probability `p₀ = d_r / d₀` gives, for each admissible `r_reg`-tuple `Q` of subgraphs of `P`
(`K := |⋃ K_j(Q_i)| ≥ δ₁ |K_j(P)|`), retained count `(d_r ± δ₀) K` in expectation, and Hoeffding's
inequality bounds the deviation `≥ δ₁ K / 2` by `2 exp(-δ₁² K / 2) ≤ 2 exp(-δ₁³ |K_j(P)| / 2)`.
A union bound over the at most `2^{r_reg |P|}` tuples is `< 1` under `hbig`, so some realization
`X' ⊆ X` is `(d_r, δ₁, r_reg)`-regular w.r.t. `P`.

The random model is encoded as a finite weighted sum: a subset `A ⊆ U` gets weight
`p^{|A|} (1-p)^{|U \ A|}` (`wt`).  The moment generating function of `|A ∩ T|` factorises
(`mgf_eq`), Hoeffding's lemma `1 - p + p e^λ ≤ e^{pλ + λ²/8}` (`hoeffding_scalar`, from Mathlib's
measure-theoretic Hoeffding lemma on a two-point space) gives the Chernoff tail (`bad_mass_le`), and
a union bound over all tuples finishes the proof.
-/

namespace CubicSize

open Finset Real MeasureTheory ProbabilityTheory

/-! ## Hoeffding's lemma for a Bernoulli variable -/

/-- **Hoeffding's lemma** for a `Bernoulli(p)` variable: `E e^{λ(B - p)} ≤ e^{λ²/8}`. -/
private lemma hoeffding_scalar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    (1 - p + p * exp l) * exp (-(l * p)) ≤ exp (l ^ 2 / 8) := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp [μ]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp⟩
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 - p) * f false + p * f true := by
    intro f
    rw [integral_fintype _]
    · simp [μ, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
        ENNReal.toReal_ofReal hp0]
      ring
    · exact Integrable.of_finite
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (Measurable.of_discrete.aemeasurable) (ae_of_all _ (fun b => by cases b <;> simp [X]))).mgf_le l
  have hm : μ[X] = p := by rw [hint]; simp [X]
  unfold mgf at h
  rw [hint, hm] at h
  simp only [X] at h
  convert h using 1
  · simp; rw [show l * (1 - p) = l + -(l * p) by ring, exp_add]; ring_nf
  · congr 1; norm_num; ring

/-! ## The finite random-subset model -/

variable {α : Type*} [DecidableEq α]

/-- Weight of the outcome `A ⊆ U` when every element of `U` is kept independently with
probability `p`. -/
noncomputable def sliceWt (p : ℝ) (U A : Finset α) : ℝ :=
  (∏ _x ∈ A, p) * ∏ _x ∈ U \ A, (1 - p)

private lemma sliceWt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U A : Finset α) :
    0 ≤ sliceWt p U A :=
  mul_nonneg (prod_nonneg fun _ _ => hp0) (prod_nonneg fun _ _ => by linarith)

/-- The moment generating function of the number of retained elements satisfying `S`. -/
private lemma mgf_eq (p : ℝ) (U : Finset α) (S : α → Prop) [DecidablePred S] (l : ℝ) :
    ∑ A ∈ U.powerset, sliceWt p U A * exp (l * (A.filter S).card) =
      (1 - p + p * exp l) ^ (U.filter S).card := by
  have h1 : ∀ A ∈ U.powerset, sliceWt p U A * exp (l * (A.filter S).card) =
      (∏ x ∈ A, p * exp (l * if S x then 1 else 0)) * ∏ _x ∈ U \ A, (1 - p) := by
    intro A _
    have : exp (l * (A.filter S).card) = ∏ x ∈ A, exp (l * if S x then 1 else 0) := by
      rw [← exp_sum, ← mul_sum, card_filter]; push_cast; rfl
    rw [this, prod_mul_distrib, sliceWt]; ring
  rw [sum_congr rfl h1, ← prod_add, ← prod_const, prod_filter]
  refine prod_congr rfl fun x _ => ?_
  split_ifs <;> simp; ring

/-- The weights form a probability distribution. -/
private lemma sum_sliceWt (p : ℝ) (U : Finset α) : ∑ A ∈ U.powerset, sliceWt p U A = 1 := by
  have := mgf_eq p U (fun _ => False) 0
  simpa using this

/-- Centred MGF bound: `E e^{λ(|A ∩ S| - p|U ∩ S|)} ≤ e^{|U ∩ S| λ²/8}`. -/
private lemma mgf_centred_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset α) (S : α → Prop)
    [DecidablePred S] (l : ℝ) :
    ∑ A ∈ U.powerset, sliceWt p U A *
        exp (l * ((A.filter S).card - p * (U.filter S).card)) ≤
      exp ((U.filter S).card * (l ^ 2 / 8)) := by
  have h1 : ∀ A ∈ U.powerset, sliceWt p U A *
      exp (l * ((A.filter S).card - p * (U.filter S).card)) =
      (sliceWt p U A * exp (l * (A.filter S).card)) * exp (-(l * p)) ^ (U.filter S).card := by
    intro A _
    rw [← exp_nat_mul, mul_assoc, ← exp_add]; ring_nf
  rw [sum_congr rfl h1, ← sum_mul, mgf_eq, ← mul_pow, exp_nat_mul]
  have h0 : 0 ≤ (1 - p + p * exp l) * exp (-(l * p)) :=
    mul_nonneg (add_nonneg (by linarith) (mul_nonneg hp0 (exp_pos l).le)) (exp_pos _).le
  exact pow_le_pow_left₀ h0 (hoeffding_scalar p hp0 hp1 l) _

/-- **Chernoff–Hoeffding tail for one test set.**  If `n = |U ∩ S|` satisfies
`|n - d₀ K| ≤ δ₀ K`, `n ≤ K` and `K ≥ δ₁ M`, then the outcomes `A` whose retained count leaves
`(d_r ± δ₁) K` (with `d_r = p d₀`, `2δ₀ ≤ δ₁`) have total weight at most `2 exp(-δ₁³ M / 2)`. -/
private lemma bad_mass_le {p d₀ dr δ₀ δ₁ K M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset α) (S : α → Prop) [DecidablePred S]
    (hreg : |((U.filter S).card : ℝ) - d₀ * K| ≤ δ₀ * K) (hnK : ((U.filter S).card : ℝ) ≤ K)
    (hKM : δ₁ * M ≤ K) (hdr : dr = p * d₀) (hδ₀ : 0 ≤ δ₀) (hδ : 2 * δ₀ ≤ δ₁) :
    ∑ A ∈ U.powerset, (if δ₁ * K < |((A.filter S).card : ℝ) - dr * K| then sliceWt p U A else 0)
      ≤ 2 * exp (-(δ₁ ^ 3 * M / 2)) := by
  set n : ℝ := ((U.filter S).card : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := hn0.trans hnK
  have hδ₁ : 0 ≤ δ₁ := by linarith
  set l : ℝ := 2 * δ₁
  set t : ℝ := δ₁ * K / 2
  have hl : 0 ≤ l := by positivity
  obtain ⟨hlo, hup⟩ := abs_le.mp hreg
  have e1 : p * (n - d₀ * K) ≤ δ₀ * K := by
    nlinarith [mul_le_mul_of_nonneg_left hup hp0, mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg hδ₀ hK0)]
  have e2 : -(δ₀ * K) ≤ p * (n - d₀ * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hlo hp0, mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg hδ₀ hK0)]
  -- pointwise domination of the bad indicator by two exponential moments
  have hpt : ∀ A ∈ U.powerset,
      (if δ₁ * K < |((A.filter S).card : ℝ) - dr * K| then sliceWt p U A else 0) ≤
        sliceWt p U A * exp (l * ((A.filter S).card - p * n)) * exp (-(l * t)) +
        sliceWt p U A * exp ((-l) * ((A.filter S).card - p * n)) * exp (-(l * t)) := by
    intro A _
    have hw := sliceWt_nonneg hp0 hp1 U A
    have hE : ∀ z, 0 ≤ sliceWt p U A * exp z * exp (-(l * t)) := fun z => by positivity
    split_ifs with hb
    · set Y : ℝ := ((A.filter S).card : ℝ)
      have key : t ≤ Y - p * n ∨ t ≤ -(Y - p * n) := by
        rcases lt_abs.mp hb with h | h
        · left; simp only [t]; rw [hdr] at h; nlinarith
        · right; simp only [t]; rw [hdr] at h; nlinarith
      rcases key with h | h
      · have : 1 ≤ exp (l * (Y - p * n)) * exp (-(l * t)) := by
          rw [← exp_add]; exact one_le_exp (by nlinarith)
        have := hE ((-l) * (Y - p * n))
        nlinarith
      · have : 1 ≤ exp ((-l) * (Y - p * n)) * exp (-(l * t)) := by
          rw [← exp_add]; exact one_le_exp (by nlinarith)
        have := hE (l * (Y - p * n))
        nlinarith
    · exact add_nonneg (hE _) (hE _)
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  have m1 := mgf_centred_le hp0 hp1 U S l
  have m2 := mgf_centred_le hp0 hp1 U S (-l)
  have hexp : exp (n * (l ^ 2 / 8)) * exp (-(l * t)) ≤ exp (-(δ₁ ^ 3 * M / 2)) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    simp only [l, t]
    nlinarith [mul_nonneg (sq_nonneg δ₁) (sub_nonneg.2 hnK),
      mul_nonneg (sq_nonneg δ₁) (sub_nonneg.2 hKM)]
  have hn : (-l) ^ 2 = l ^ 2 := by ring
  rw [hn] at m2
  have hpos := (exp_pos (-(l * t))).le
  nlinarith [mul_le_mul_of_nonneg_right m1 hpos, mul_le_mul_of_nonneg_right m2 hpos]

/-! ## Theorem 3.2, Step 2: slicing -/

/-- **Hoeffding slicing.** -/
theorem slice {N : ℕ} (cr : Finset (Fin N) → Prop) (j : ℕ) (P X : Set (Finset (Fin N)))
    (d₀ dr δ₀ δ₁ : ℝ) (rr : ℕ) (hX : X ⊆ KClique cr j P) (hreg : IsRegular cr j X P d₀ δ₀ rr)
    (hdr : 0 < dr) (hdd : dr ≤ d₀) (hd₀ : d₀ ≤ 1) (hδ₀ : 0 ≤ δ₀) (hδ : 2 * δ₀ ≤ δ₁)
    (hbig : ((rr : ℝ) * P.ncard + 1) * Real.log 2 < δ₁ ^ 3 * (KClique cr j P).ncard / 2) :
    ∃ X' ⊆ X, IsRegular cr j X' P dr δ₁ rr := by
  classical
  have hd0 : 0 < d₀ := hdr.trans_le hdd
  set p : ℝ := dr / d₀
  have hp0 : 0 ≤ p := (div_pos hdr hd0).le
  have hp1 : p ≤ 1 := (div_le_one hd0).mpr hdd
  have hdrp : dr = p * d₀ := by simp only [p]; field_simp
  set M : ℝ := ((KClique cr j P).ncard : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hδ₁ : 0 ≤ δ₁ := by linarith
  set U : Finset (Finset (Fin N)) := X.toFinite.toFinset
  set Pf : Finset (Finset (Fin N)) := P.toFinite.toFinset
  -- test sets indexed by tuples of sub-families of `P`
  let C : (Fin rr → Finset (Finset (Fin N))) → Set (Finset (Fin N)) :=
    fun q => ⋃ i, KClique cr j (↑(q i) : Set (Finset (Fin N)))
  let Kq : (Fin rr → Finset (Finset (Fin N))) → ℝ := fun q => ((C q).ncard : ℝ)
  let G := Fintype.piFinset (fun _ : Fin rr => Pf.powerset)
  let bad : (Fin rr → Finset (Finset (Fin N))) → Finset (Finset (Fin N)) → Prop :=
    fun q A => δ₁ * M ≤ Kq q ∧ δ₁ * Kq q < |((A.filter (· ∈ C q)).card : ℝ) - dr * Kq q|
  -- per-tuple bound
  have hq : ∀ q ∈ G, ∑ A ∈ U.powerset, (if bad q A then sliceWt p U A else 0)
      ≤ 2 * exp (-(δ₁ ^ 3 * M / 2)) := by
    intro q hqG
    by_cases hK : δ₁ * M ≤ Kq q
    · have hsub : ∀ i, (↑(q i) : Set (Finset (Fin N))) ⊆ P := by
        intro i x hx
        have := (mem_powerset.mp (Fintype.mem_piFinset.mp hqG i)) hx
        simpa [Pf] using this
      have hXC : X ∩ C q = ↑(U.filter (· ∈ C q)) := by ext x; simp [U]
      have hreg' := hreg (fun i => ↑(q i)) hsub (by
        refine le_trans ?_ hK
        exact mul_le_mul_of_nonneg_right (by linarith) hM0)
      rw [show (⋃ i, KClique cr j (↑(q i) : Set (Finset (Fin N)))) = C q from rfl, hXC,
        Set.ncard_coe_finset] at hreg'
      have hnK : ((U.filter (· ∈ C q)).card : ℝ) ≤ Kq q := by
        have := Set.ncard_le_ncard (show (↑(U.filter (· ∈ C q)) : Set _) ⊆ C q by
          intro x hx; simp at hx; exact hx.2) (Set.toFinite _)
        rw [Set.ncard_coe_finset] at this
        simp only [Kq]; exact_mod_cast this
      refine le_trans (le_of_eq ?_) (bad_mass_le hp0 hp1 U (· ∈ C q) hreg' hnK hK hdrp hδ₀ hδ)
      refine sum_congr rfl fun A _ => ?_
      simp only [bad, hK, true_and, Kq]
    · have : ∀ A ∈ U.powerset, (if bad q A then sliceWt p U A else 0) = 0 := by
        intro A _; simp [bad, hK]
      rw [sum_congr rfl this, sum_const_zero]; positivity
  -- the union bound is `< 1`
  have hGcard : (G.card : ℝ) = (2 : ℝ) ^ (P.ncard * rr) := by
    simp only [G, Fintype.card_piFinset, card_powerset, prod_const, card_univ, Fintype.card_fin]
    rw [Set.ncard_eq_toFinset_card P P.toFinite]; push_cast; ring
  have hunion : (G.card : ℝ) * (2 * exp (-(δ₁ ^ 3 * M / 2))) < 1 := by
    rw [hGcard, ← mul_assoc, ← pow_succ, ← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_nat_mul,
      ← exp_add, exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← exp_zero]; apply exp_lt_exp.mpr
    push_cast
    have : ((rr : ℝ) * P.ncard + 1) * Real.log 2 = ((P.ncard : ℝ) * rr + 1) * Real.log 2 := by ring
    linarith
  -- some outcome avoids every bad event
  have hex : ∃ A ∈ U.powerset, ∀ q ∈ G, ¬ bad q A := by
    by_contra hne
    push Not at hne
    have h1 : ∀ A ∈ U.powerset, sliceWt p U A ≤
        ∑ q ∈ G, (if bad q A then sliceWt p U A else 0) := by
      intro A hA
      obtain ⟨q, hqG, hb⟩ := hne A hA
      have := single_le_sum (f := fun q => if bad q A then sliceWt p U A else 0)
        (fun q _ => by split_ifs <;> simp [sliceWt_nonneg hp0 hp1]) hqG
      simpa [hb] using this
    have h2 := sum_le_sum h1
    rw [sum_sliceWt, sum_comm] at h2
    have h3 := sum_le_sum hq
    rw [sum_const, nsmul_eq_mul] at h3
    linarith
  obtain ⟨A, hAU, hA⟩ := hex
  have hAX : (↑A : Set (Finset (Fin N))) ⊆ X := by
    intro x hx; have := mem_powerset.mp hAU hx; simpa [U] using this
  refine ⟨↑A, hAX, ?_⟩
  intro Q hQ hKQ
  let q : Fin rr → Finset (Finset (Fin N)) := fun i => Pf.filter (· ∈ Q i)
  have hqQ : ∀ i, (↑(q i) : Set (Finset (Fin N))) = Q i := by
    intro i; ext x; simp only [q, Pf, coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hQ i h, h⟩⟩
  have hqG : q ∈ G := Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (filter_subset _ _)
  have hCQ : C q = ⋃ i, KClique cr j (Q i) := by simp only [C, hqQ]
  have hb := hA q hqG
  have hAC : (↑A : Set (Finset (Fin N))) ∩ C q = ↑(A.filter (· ∈ C q)) := by ext x; simp
  simp only [bad, not_and, not_lt] at hb
  have := hb (by simpa [Kq, hCQ] using hKQ)
  rw [← hCQ, hAC, Set.ncard_coe_finset]
  exact this

end CubicSize
