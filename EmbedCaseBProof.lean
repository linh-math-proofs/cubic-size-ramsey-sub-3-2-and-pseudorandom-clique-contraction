module

public import EmbedCaseB
public import EmbedCaseBAux

@[expose] public section

/-! # EmbedCaseBProof: Case (b) of Proposition 3.1

Section 3.2 of the source proof, Case (b): the component `𝒞` of `h` in `(∂H)[U]` has
`2 ≤ |𝒞| < Δ_cx^5` vertices; counting and extension with error `α'/16` on the bounded-order
complex `(∂H)[V(𝒞)]`, hereditary restriction, and (3.1) on strict subsets of `U` give (3.3).
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Case (b) -/

/-- **Case (b)** of Proposition 3.1, inequality (3.3): if the component `𝒞` of `h` in
`(∂H)[U]` has `2 ≤ |𝒞| < Δ_cx^5` vertices, then
`|𝓔_all(U)| ≥ (1 - 3α'/8) · stepFactor · σ(U ∖ {h})`.  Uses counting and extension with
`β = α'/16` on complexes of order `< Δ_cx^5`, hereditary restriction, and (3.1) on strict
subsets of `U` (telescoped from `V(𝒟) = U ∖ V(𝒞)` to `U ∖ {h}`). -/
theorem caseB_Eall_lower {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hext : ExtendsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC2 : 2 ≤ (compOf H U h).card) (hC : (compOf H U h).card < (Δ * 2 ^ r) ^ 5)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) :
    (1 - 3 * α' / 8) * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) ≤
      ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) := by
  classical
  -- Vocabulary: `C = V(𝒞)`, `Ch = V(𝒞_h)`, `U' = U ∖ {h}`, `D = V(𝒟) = U ∖ V(𝒞)`.
  set C := compOf H U h with hCdef
  have hhC : h ∈ C := self_mem_compOf H hh
  have hCU : C ⊆ U := compOf_subset H U h
  have hChC : C.erase h ⊆ C := Finset.erase_subset h C
  have hChU : C.erase h ⊆ U.erase h := fun x hx =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hCU (Finset.mem_of_mem_erase hx)⟩
  have hDU : U \ C ⊆ U.erase h := fun x hx => by
    obtain ⟨hxU, hxC⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun hxh => hxC (by rw [hxh]; exact hhC), hxU⟩
  have hU'D : U.erase h \ (U \ C) = C.erase h := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxh, hxU⟩, hn⟩
      exact ⟨hxh, by by_contra hc; exact hn ⟨hxU, hc⟩⟩
    · rintro ⟨hxh, hxC⟩
      exact ⟨⟨hxh, hCU hxC⟩, fun h' => h'.2 hxC⟩
  have hcov : ∀ x ∈ U.erase h, x ∈ C.erase h ∨ x ∈ U \ C := fun x hx => by
    by_cases hxC : x ∈ C
    · exact Or.inl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hxC⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxC⟩)
  have hcardC : (C.erase h).card + 1 = C.card := Finset.card_erase_add_one hhC
  have hloc : ∀ i e, e ∈ bdry H i → e ⊆ U → h ∈ e → e ⊆ C :=
    fun i e he heU hhe => sub_comp_of_edge he heU hhe hhC
  -- Parameters.
  have hα' := hB.hα'
  have hdpos : ∀ i, 2 ≤ i → i ≤ r → 0 < d i := fun i h2 h3 => (hB.hd i h2 h3).1
  set Lr : ℝ := ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 with hLr
  have hLr1 : 1 ≤ Lr := by
    have : 1 ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
      have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by have := hB.hΔ; omega) (by positivity))
      exact_mod_cast this
    exact one_le_pow₀ this
  have hα'L : α' * Lr ≤ 1 / 4 := by
    have h1 := hB.hα'1
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hα'4 : α' ≤ 1 / 4 := by nlinarith
  have hChL : ((C.erase h).card : ℝ) ≤ Lr := by
    have : (C.erase h).card ≤ (Δ * 2 ^ r) ^ 5 := by omega
    rw [hLr]; exact_mod_cast this
  set X := stepFactor r d s H U h with hXdef
  have hX0 : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi => by
    obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hi
    exact pow_nonneg (hdpos i h2 h3).le _)
  have hXeq : (s : ℝ) ^ (C.card - (C.erase h).card) * ∏ i ∈ Finset.Icc 2 r,
      d i ^ (edgesIn (bdry H) i C - edgesIn (bdry H) i (C.erase h)) = X := by
    rw [hXdef, stepFactor, show C.card - (C.erase h).card = 1 by omega, pow_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [stepExp_comp H hh i]
  set Y : ℝ := (s : ℝ) ^ (C.erase h).card * ∏ i ∈ Finset.Icc 2 r,
      d i ^ edgesIn (bdry H) i (C.erase h) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (Finset.prod_nonneg fun i hi => by
      obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hi
      exact pow_nonneg (hdpos i h2 h3).le _)
  set σ' : ℝ := (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) with hσ'
  set σD : ℝ := (sigma cls G ψ H 𝒴 (U \ C) : ℝ) with hσD
  have hσD0 : 0 ≤ σD := Nat.cast_nonneg _
  have hσ'0 : 0 ≤ σ' := Nat.cast_nonneg _
  -- (1) Telescoping (3.1) from `V(𝒟)` to `U ∖ {h}`.
  have hIH' : ∀ W ⊆ U.erase h, Step31 cls G ψ H 𝒴 d s α' W := fun W hW =>
    IH W (Finset.ssubset_of_subset_of_ssubset hW (Finset.erase_ssubset hh))
  have htel := sigma_telescopeB (cls := cls) (G := G) (ψ := ψ) (H := H) (𝒴 := 𝒴) (d := d)
    (s := s) (by linarith) hdpos hIH' (C.erase h).card (U.erase h) hDU subset_rfl
    (by rw [hU'D])
  have hprodY : ∏ i ∈ Finset.Icc 2 r,
      d i ^ (edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ C)) =
      ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (C.erase h) :=
    Finset.prod_congr rfl fun i hi => by
      rw [edgesIn_split H hh (by have := (Finset.mem_Icc.mp hi).1; omega)]
  rw [hprodY, ← hYdef, ← hσD, ← hσ'] at htel
  have hpow : 3 / 4 ≤ (1 - α') ^ (C.erase h).card := by
    have := one_add_mul_le_pow (a := -α') (by linarith) (C.erase h).card
    rw [← sub_eq_add_neg] at this
    nlinarith
  have hYσ : Y * σD ≤ 4 / 3 * σ' := by
    have h1 : 3 / 4 * (Y * σD) ≤ (1 - α') ^ (C.erase h).card * Y * σD := by
      have := mul_le_mul_of_nonneg_right hpow (mul_nonneg hY0 hσD0)
      linarith [show (1 - α') ^ (C.erase h).card * Y * σD =
        (1 - α') ^ (C.erase h).card * (Y * σD) by ring]
    linarith
  -- (2) Counting and extension on `𝒞_h → 𝒞`.
  have hK := bdry_isComplex ψ H hB.hψ
  have hcopies : ((Copies r cls G ψ (bdry H) (C.erase h)).ncard : ℝ) ≤ (1 + α' / 16) * Y := by
    have := countsAt_induced hcnt hK (C.erase h) (by omega)
    rw [abs_le] at this
    rw [hYdef]; linarith [this.2]
  have hAt := extendsAt_induced hext hK hChC (by omega) (by omega) hC.le
  rw [hXeq] at hAt
  set Atyp := {f₀ | f₀ ∈ Copies r cls G ψ (bdry H) (C.erase h) ∧
        ¬ |((ExtTo (cls := cls) G ψ (bdry H) hChC f₀).ncard : ℝ) - X| ≤ α' / 16 * X}
    with hAtdef
  -- (3) Maps of `Φ_𝒴(U ∖ {h})` restricting into `Atyp`.
  set Q := {φ' : {x // x ∈ U.erase h} → Fin N | resSub hChU φ' ∈ Atyp} with hQ
  have hBad : (((Phi cls G ψ H 𝒴 (U.erase h)) ∩ Q).ncard : ℝ) ≤ Atyp.ncard * σD := by
    have h1 : ((Phi cls G ψ H 𝒴 (U.erase h)) ∩ Q).ncard ≤
        (Atyp ×ˢ Phi cls G ψ H 𝒴 (U \ C)).ncard := by
      refine Set.ncard_le_ncard_of_injOn
        (fun f => (resSub hChU f, resSub hDU f)) (fun f hf => ?_)
        (resSub_pair_injective hChU hDU hcov).injOn (Set.toFinite _)
      exact ⟨hf.2, Phi_restrict cls G ψ H 𝒴 hDU hf.1⟩
    rw [Set.ncard_prod] at h1
    rw [hσD, sigma]; exact_mod_cast h1
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Phi cls G ψ H 𝒴 (U.erase h)) Q
    (Set.toFinite _)
  have hTyp : (1 - 3 * (α' / 16)) * σ' ≤
      (((Phi cls G ψ H 𝒴 (U.erase h)) \ Q).ncard : ℝ) := by
    have hs' : (((Phi cls G ψ H 𝒴 (U.erase h)) ∩ Q).ncard : ℝ) +
        (((Phi cls G ψ H 𝒴 (U.erase h)) \ Q).ncard : ℝ) = σ' := by
      rw [hσ', sigma]; exact_mod_cast hsplit
    have hb1 : (Atyp.ncard : ℝ) * σD ≤ α' / 16 * (1 + α' / 16) * Y * σD := by
      have : (Atyp.ncard : ℝ) ≤ α' / 16 * (1 + α' / 16) * Y := by
        refine hAt.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcopies (by linarith)
      exact mul_le_mul_of_nonneg_right this hσD0
    have hb2 : α' / 16 * (1 + α' / 16) * Y * σD ≤ 3 * (α' / 16) * σ' := by
      have : α' / 16 * (1 + α' / 16) * Y * σD = α' / 16 * (1 + α' / 16) * (Y * σD) := by ring
      rw [this]
      have hb : 0 ≤ α' / 16 * (1 + α' / 16) := by positivity
      calc α' / 16 * (1 + α' / 16) * (Y * σD) ≤ α' / 16 * (1 + α' / 16) * (4 / 3 * σ') :=
            mul_le_mul_of_nonneg_left hYσ hb
        _ = (α' / 16 * σ') * ((1 + α' / 16) * (4 / 3)) := by ring
        _ ≤ (α' / 16 * σ') * 3 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * (α' / 16) * σ' := by ring
    linarith
  -- (4) Every typical `φ'` has at least `(1 - β) X - m` extensions in `𝓔_all(U)`.
  have hfib : ∀ φ' ∈ (Phi cls G ψ H 𝒴 (U.erase h)) \ Q,
      (1 - α' / 16) * X - m ≤
        ({f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ'}.ncard : ℝ) := by
    intro φ' hφ'
    obtain ⟨hφP, hφQ⟩ := hφ'
    have hrc : resSub hChU φ' ∈ Copies r cls G ψ (bdry H) (C.erase h) :=
      (Phi_restrict cls G ψ H 𝒴 hChU hφP).1
    have hext' : (1 - α' / 16) * X ≤
        ((ExtTo (cls := cls) G ψ (bdry H) hChC (resSub hChU φ')).ncard : ℝ) := by
      have : |((ExtTo (cls := cls) G ψ (bdry H) hChC (resSub hChU φ')).ncard : ℝ) - X| ≤
          α' / 16 * X := by
        by_contra hn
        exact hφQ ⟨hrc, hn⟩
      rw [abs_le] at this
      linarith [this.1]
    set Ext := ExtTo (cls := cls) G ψ (bdry H) hChC (resSub hChU φ') with hExt
    set Vals := (fun g : {x // x ∈ C} → Fin N => g ⟨h, hhC⟩) '' Ext with hVals
    have hEV : Ext.ncard ≤ Vals.ncard := by
      refine Set.ncard_le_ncard_of_injOn _ (fun g hg => ⟨g, hg, rfl⟩) ?_ (Set.toFinite _)
      intro g₁ hg₁ g₂ hg₂ heq
      funext x
      by_cases hxh : x.1 = h
      · have : x = ⟨h, hhC⟩ := Subtype.ext hxh
        rw [this]; exact heq
      · have hx' : x.1 ∈ C.erase h := Finset.mem_erase.mpr ⟨hxh, x.2⟩
        have e1 := congrFun hg₁.2 ⟨x.1, hx'⟩
        have e2 := congrFun hg₂.2 ⟨x.1, hx'⟩
        simp only [resSub] at e1 e2
        exact e1.trans e2.symm
    have hVG : (Vals.ncard : ℝ) ≤ ((Vals \ Set.range φ').ncard : ℝ) + m := by
      have h1 := Set.ncard_le_ncard_sdiff_add_ncard Vals (Set.range φ') (Set.toFinite _)
      have h2 := ncard_range_le_card φ'
      have h3 : (U.erase h).card ≤ m := by
        simpa using Finset.card_le_univ (U.erase h)
      have : Vals.ncard ≤ (Vals \ Set.range φ').ncard + m := by omega
      exact_mod_cast this
    have hGF : (Vals \ Set.range φ').ncard ≤
        {f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ'}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (glue U h φ') (fun v hv => ?_)
        ((glue_injective_v U hh φ').injOn) (Set.toFinite _)
      obtain ⟨⟨g, hg, rfl⟩, hvr⟩ := hv
      refine ⟨⟨glue_mem_copies hhC hCU hloc hChU hφP.1 hg hvr, ?_⟩, resErase_glue U h φ' _⟩
      rw [resErase_glue]; exact hφP
    have : ((Ext.ncard : ℕ) : ℝ) ≤ Vals.ncard := by exact_mod_cast hEV
    have : (((Vals \ Set.range φ').ncard : ℕ) : ℝ) ≤
        {f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ'}.ncard := by exact_mod_cast hGF
    linarith
  have hmain := card_mul_le_of_fiber (resErase U h) (Eall cls G ψ H 𝒴 U h)
    ((Phi cls G ψ H 𝒴 (U.erase h)) \ Q) _ hfib
  -- (5) `m ≤ c s ≤ (α'/8) β_min s ≤ (α'/8) X`.
  have hmX : (m : ℝ) ≤ α' / 8 * X := by
    have h1 := hB.hm
    have h2 : c * s ≤ α' / 8 * βmin r Δ d α' * s :=
      mul_le_mul_of_nonneg_right hB.hc (Nat.cast_nonneg _)
    have h3 := step_factor_ge (by have := hB.hr; omega) hB.hψ hB.hdeg hB.hd (show α' ≤ 1 by linarith) s U h hh
    have h4 : (1 - α') * X ≤ X := by nlinarith
    have h5 : α' / 8 * βmin r Δ d α' * s ≤ α' / 8 * X := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith)
    linarith
  have hk : (1 - 3 * (α' / 16)) * X ≤ (1 - α' / 16) * X - m := by linarith
  have hk0 : 0 ≤ (1 - 3 * (α' / 16)) * X := mul_nonneg (by linarith) hX0
  have hT0 : 0 ≤ (1 - 3 * (α' / 16)) * σ' := mul_nonneg (by linarith) hσ'0
  calc (1 - 3 * α' / 8) * X * σ' ≤ ((1 - 3 * (α' / 16)) * σ') * ((1 - 3 * (α' / 16)) * X) := by
        have h0 : 0 ≤ (3 * (α' / 16)) ^ 2 * (X * σ') :=
          mul_nonneg (sq_nonneg _) (mul_nonneg hX0 hσ'0)
        have e : ((1 - 3 * (α' / 16)) * σ') * ((1 - 3 * (α' / 16)) * X) =
            (1 - 3 * α' / 8) * X * σ' + (3 * (α' / 16)) ^ 2 * (X * σ') := by ring
        linarith
    _ ≤ (((Phi cls G ψ H 𝒴 (U.erase h)) \ Q).ncard : ℝ) * ((1 - α' / 16) * X - m) :=
        mul_le_mul hTyp hk hk0 (Nat.cast_nonneg _)
    _ ≤ _ := hmain

end CubicSize
