module

public import CaseCMass
public import CaseCFiberLower

@[expose] public section

/-! # EmbedCaseC: Case (c) of Proposition 3.1 (hereditary 3-shell induction)

Section 3.2 of the source proof, Case (c): the component `𝒞` of `h` in `(∂H)[U]` has
`|𝒞| ≥ Δ_cx^5` vertices.  With the distance shells `𝒩_h` (distance `1`), `𝒩_h^*`
(distance `3`), `ℬ = J[{h} ∪ V(𝒩_h)]` and `ℱ` (distances `1, 2, 3`), the typical copies
`𝒯` of `𝒩_h` (extension lemma with error `ε_r`) and the useful pairs `(N_h, N_h^*)` (dense
counting / dense extension with error `ε_{r-1}`, Markov) give inequality (3.3).

* `epsR r Δ d α' = min((α'/12)², d_r^{2Δ_cx³}/100)`;
* `epsR1 r Δ d α' = ε_r²/256 · (∏_{i=2}^r d_i)^{4(2Δ_cx⁴ + Δ_cx²)}`;
* `caseC_Eall_lower`: (3.3) in Case (c).
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-- `ε_r = min((α'/12)², d_r^{2 Δ_cx³} / 100)` with `Δ_cx = Δ 2^r`. -/
noncomputable def epsR (r Δ : ℕ) (d : ℕ → ℝ) (α' : ℝ) : ℝ :=
  min ((α' / 12) ^ 2) (d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100)

/-- `ε_{r-1} = ε_r² / 256 · (∏_{i=2}^r d_i)^{4(2 Δ_cx⁴ + Δ_cx²)}`. -/
noncomputable def epsR1 (r Δ : ℕ) (d : ℕ → ℝ) (α' : ℝ) : ℝ :=
  epsR r Δ d α' ^ 2 / 256 *
    (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2))

/-- The lower bound on `s₀` used in Case (c):
`s ≥ 2 Δ_cx⁴ / (√ε_{r-1} ∏_{i=2}^r d_i^{2 Δ_cx⁴})`. -/
noncomputable def s0C (r Δ : ℕ) (d : ℕ → ℝ) (α' : ℝ) : ℝ :=
  2 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 4 /
    (Real.sqrt (epsR1 r Δ d α') * ∏ i ∈ Finset.Icc 2 r, d i ^ (2 * (Δ * 2 ^ r) ^ 4))

/-- `α' ≤ 1`. -/
private lemma hα'_le_one {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ}
    (hB : Basic31 cls G ψ H Δ d s α' c) : α' ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
    have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (by have := hB.hΔ; positivity)
    exact_mod_cast this
  have h5 : (1 : ℝ) ≤ 4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 := by
    have := one_le_pow₀ (n := 5) h1
    linarith
  exact hB.hα'1.trans ((div_le_one (by linarith)).mpr h5)

private lemma stepFactor_nonneg'' {H : Finset (Finset (Fin m))} {d : ℕ → ℝ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (s : ℕ) (U : Finset (Fin m)) (h : Fin m) :
    0 ≤ stepFactor r d s H U h := by
  unfold stepFactor
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi => ?_)
  obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
  exact pow_nonneg (hd i h2 hr).1.le _

/-- **Case (c)** of Proposition 3.1, inequality (3.3): if the component `𝒞` of `h` in
`(∂H)[U]` has `|𝒞| ≥ Δ_cx^5` vertices, then
`|𝓔_all(U)| ≥ (1 - 3α'/8) · stepFactor · σ(U ∖ {h})`.  Uses counting (`β = α'/16`),
extension with error `ε_r`, dense counting / dense extension with error `ε_{r-1}` on
complexes of order `≤ Δ_cx^5`, hereditary restriction and (3.1) on strict subsets of `U`. -/
theorem caseC_Eall_lower {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hextr : ExtendsAt cls G d s (epsR r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hdense : DenseAt cls G d s (epsR1 r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hs0 : s0C r Δ d α' ≤ s)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) :
    (1 - 3 * α' / 8) * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) ≤
      ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) := by
  have hα1 : α' ≤ 1 := hα'_le_one hB
  have hdr := hB.hd r (by have := hB.hr; omega) le_rfl
  have hε0 : 0 < epsR r Δ d α' := by
    unfold epsR
    exact lt_min (by have := hB.hα'; positivity) (by have := hdr.1; positivity)
  have hεr_le : epsR r Δ d α' ≤ d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100 := min_le_right _ _
  have hε1_0 : 0 < epsR1 r Δ d α' := by
    unfold epsR1
    have hp : 0 < ∏ i ∈ Finset.Icc 2 r, d i := Finset.prod_pos fun i hi =>
      (hB.hd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1
    positivity
  have hbad := caseC_atypical_mass (𝒴 := 𝒴) hB hε0 hε1_0 hcnt hextr hdense hεr_le rfl hs0
    U h hh hC IH
  have hgood := caseC_typical_sum (𝒴 := 𝒴) (ε := epsR r Δ d α') hB U h hh
  have hsplit := sigma_eq_good_add_bad cls G ψ H 𝒴 d s (epsR r Δ d α') U h
  have hfac := step_factor_ge (by have := hB.hr; omega) hB.hψ hB.hdeg hB.hd hα1 s U h hh
  have hX0 : 0 ≤ stepFactor r d s H U h := stepFactor_nonneg'' hB.hd s U h
  set X := stepFactor r d s H U h
  set ε := epsR r Δ d α'
  set g := ((caseCGood cls G ψ H 𝒴 d s ε U h).ncard : ℝ)
  set b := ((caseCBad cls G ψ H 𝒴 d s ε U h).ncard : ℝ)
  set E := ((Eall cls G ψ H 𝒴 U h).ncard : ℝ)
  have hσ : (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) = g + b := by rw [hsplit]; push_cast; rfl
  rw [hσ] at hbad ⊢
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hα0 := hB.hα'
  -- `√ε ≤ α'/12` and `ε ≤ α'/144`
  have hεle : ε ≤ (α' / 12) ^ 2 := min_le_left _ _
  have hsq : Real.sqrt ε ≤ α' / 12 := by
    calc Real.sqrt ε ≤ Real.sqrt ((α' / 12) ^ 2) := Real.sqrt_le_sqrt hεle
      _ = α' / 12 := Real.sqrt_sq (by linarith)
  have hε144 : ε ≤ α' / 144 := by nlinarith
  -- `c s ≤ (α'/8) X`
  have hcs : c * s ≤ α' / 8 * X := by
    have h1 : c * s ≤ α' / 8 * βmin r Δ d α' * s :=
      mul_le_mul_of_nonneg_right hB.hc (Nat.cast_nonneg _)
    have h2 : (1 - α') * X ≤ X := by nlinarith
    nlinarith
  -- final inequality
  have hK : (1 - α' / 144 - α' / 8) * X ≤ (1 - ε) * X - c * s := by nlinarith
  have hKX : (1 - ε) * X - c * s ≤ X := by
    have : 0 ≤ c * s := mul_nonneg hB.hc0.le (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hε0.le hX0]
  have hb' : b ≤ α' / 6 * (g + b) := by nlinarith [Real.sqrt_nonneg ε]
  have hK0 : 0 ≤ (1 - ε) * X - c * s := le_trans (mul_nonneg (by nlinarith) hX0) hK
  have hEg : ((1 - ε) * X - c * s) * g ≤ E := hgood
  -- E ≥ K g ≥ K (g + b) - X b ≥ K (g+b) - X α'/6 (g+b)
  have h3 : ((1 - ε) * X - c * s) * (g + b) - X * b ≤ E := by nlinarith
  have h4 : X * b ≤ α' / 6 * X * (g + b) := by nlinarith
  have h5 : (1 - α' / 144 - α' / 8) * X * (g + b) ≤ ((1 - ε) * X - c * s) * (g + b) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have h6 : (1 - 3 * α' / 8) * X * (g + b) ≤
      (1 - α' / 144 - α' / 8) * X * (g + b) - α' / 6 * X * (g + b) := by
    have : 0 ≤ X * (g + b) := mul_nonneg hX0 (by linarith)
    nlinarith
  linarith

end CubicSize
