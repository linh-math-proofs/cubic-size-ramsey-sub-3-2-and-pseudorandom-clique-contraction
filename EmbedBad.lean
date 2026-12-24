module

public import EmbedBadAux

@[expose] public section

/-! # EmbedBad: Step (d) of Proposition 3.1 (bad `𝒴`-extensions via 2-section BFS)

Section 3.2 of the source proof, Step (d).  Every `φ ∈ 𝓔_bad(U)` contains some nonempty
`Y ∈ 𝒴_{y,κ}` with `φ(h) ∈ V(G_Y)`; `φ⁻¹` on `V(G_Y)` is determined by the root `φ(h)`
(`≤ y` choices), the preimages of the `κ - 1` other component roots (`< s^{κ-1}` choices) and a
BFS in the 2-section `2(H)` (`≤ ((r-1)Δ)^{y-κ}` choices).  Hereditary restriction to
`U ∖ ({h} ∪ W)` and `y - 1` applications of (3.1)–(3.2) bound the number of completions by
`(β_min s)^{1-y} σ(U ∖ {h})`, and `|𝒴_{y,κ}| ≤ (ε_* s)^{y-κ+1}` sums to
`|𝓔_bad(U)| ≤ (α'/4) · stepFactor · σ(U ∖ {h})`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-- **Step (d)** of Proposition 3.1:
`|𝓔_bad(U)| ≤ (α'/4) · s ∏_{i=2}^r d_i^{e_i((∂H)[U]) - e_i((∂H)[U ∖ {h}])} · σ(U ∖ {h})`,
given `|𝒴_{y,κ}| ≤ (ε_* s)^{y-κ+1}`, `ε_* ≤ α'/6`,
`ε_* ≤ (β_min/(2(r-1)Δ))^{r/(r-1)}` and (3.1) on every strict subset of `U`. -/
theorem stepD_Ebad_upper {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c εs : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hεs0 : 0 < εs) (hεs1 : εs ≤ α' / 6)
    (hεs2 : εs ≤ (βmin r Δ d α' / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (hY : ComponentBound 𝒴 (εs * s))
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) :
    ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤
      α' / 4 * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) := by
  classical
  set β := βmin r Δ d α' with hβdef
  set σ' : ℝ := (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) with hσ'
  have hΔ1 : 1 ≤ Δ := by have := hB.hΔ; omega
  have hα1 : α' ≤ 1 := alpha_le_one hB.hα'1 hΔ1
  have hβs : 1 ≤ β * s := hB.hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hβ0 : 0 < β := by
    by_contra hc
    push Not at hc
    nlinarith
  have hβ1 : β ≤ 1 := βmin_le_one hB.hd hB.hα' (by have := hB.hr; omega)
  have hbs0 : 0 < β * s := by linarith
  have hms : (m : ℝ) ≤ s := by
    have hc1 : c ≤ 1 := by
      have := hB.hc
      nlinarith [hB.hα']
    nlinarith [hB.hm, hB.hc0]
  have hσ0 : 0 ≤ σ' := Nat.cast_nonneg _
  -- (b) telescoping gives `σ((U ∖ {h}) ∖ W) ≤ σ' / (β s)^{|W|}`
  have hTU : U.erase h ⊂ U := Finset.erase_ssubset hh
  have hM : ∀ W ⊆ U.erase h, (sigma cls G ψ H 𝒴 (U.erase h \ W) : ℝ) ≤
      σ' / (β * s) ^ W.card := by
    intro W hW
    rw [le_div_iff₀ (pow_pos hbs0 _), mul_comm]
    exact sigma_telescopeD hB IH hTU W hW
  -- (a) counting
  have hcount := ebad_count hB U h hh (fun k => σ' / (β * s) ^ k)
    (fun k => div_nonneg hσ0 (pow_nonneg hbs0.le _)) hM
  -- (c) summation
  have hsum := ebad_sum (r := r) (Δ := Δ) (m := m) (s := s) hB.hr hΔ1 hεs0
    (by linarith [hB.hα']) hβ0 hβs hms hσ0 hεs2 (fun y κ => ((compClass 𝒴 y κ).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun y κ hy hκ => hY y κ hy hκ)
  -- (3.2): `β s ≤ stepFactor`
  have hfac := step_factor_ge (s := s) (by have := hB.hr; omega) hB.hψ hB.hdeg hB.hd hα1 U h hh
  have hsf : β * s ≤ stepFactor r d s H U h := by
    have hpos : 0 < (1 - α') * stepFactor r d s H U h := by linarith
    have : 0 ≤ stepFactor r d s H U h := by
      by_contra hc
      push Not at hc
      nlinarith [hB.hα']
    nlinarith [hB.hα']
  calc ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤ 3 / 2 * εs * (β * s) * σ' := hcount.trans hsum
    _ ≤ α' / 4 * (β * s) * σ' := by
        have : 3 / 2 * εs ≤ α' / 4 := by linarith
        have := mul_nonneg hbs0.le hσ0
        nlinarith
    _ ≤ α' / 4 * stepFactor r d s H U h * σ' := by
        have := mul_nonneg (by linarith [hB.hα'] : (0:ℝ) ≤ α' / 4) hσ0
        nlinarith

end CubicSize
