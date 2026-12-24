module

public import EmbedCaseCAux
public import EmbedCaseBAux

@[expose] public section

/-! # CaseCFiberLower: typical maps have many extensions (Case (c) of Proposition 3.1)

Every `φ' ∈ Φ_𝒴(U ∖ {h})` whose restriction to `V(𝒩_h)` is typical has at least
`(1 - ε_r) · s ∏ d_i^{e_i(J) - e_i(J_h)} - c s` extensions in `𝓔_all(U)`
(`caseC_fiber_lower`); summing over the typical maps gives `caseC_typical_sum`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-- Every face of `(∂H)[U]` containing `h` (any level) lies in `V(ℬ)`. -/
private lemma ball_loc {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m} :
    ∀ i e, e ∈ bdry H i → e ⊆ U → h ∈ e → e ⊆ ballSet H U h := by
  intro i e he heU hhe
  by_cases hi : 2 ≤ i
  · exact face_subset_ball hi he heU hhe
  · have hcard : e.card = i := by
      unfold bdry at he
      split_ifs at he with h1
      · subst h1; exact he
      · exact he.1
    have hle : e.card ≤ 1 := by omega
    intro y hy
    have : y = h := Finset.card_le_one.mp hle y hy h hhe
    subst this
    exact Finset.mem_insert_self _ _

/-- `V(ℬ) ∖ {h} ⊆ U ∖ {h}`. -/
private lemma ballErase_sub (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) : (ballSet H U h).erase h ⊆ U.erase h :=
  Finset.erase_subset_erase h (ballSet_subset H U h hh)

/-- An extension of `φ'|_{V(𝒩_h)}` to `V(ℬ)` is an extension of `φ'|_{V(ℬ) ∖ {h}}`. -/
private lemma extTo_transfer {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (φ : {x // x ∈ U.erase h} → Fin N) {g : {x // x ∈ ballSet H U h} → Fin N}
    (hg : g ∈ ExtTo (cls := cls) G ψ (bdry H) (nbrSet_subset_ball H U h)
      (resSub (nbrSet_subset_erase H U h) φ)) :
    g ∈ ExtTo (cls := cls) G ψ (bdry H) (Finset.erase_subset h (ballSet H U h))
      (resSub (ballErase_sub H hh) φ) := by
  refine ⟨hg.1, ?_⟩
  funext x
  have hx : x.1 ∈ nbrSet H U h := by
    obtain ⟨hxh, hxB⟩ := Finset.mem_erase.mp x.2
    rcases Finset.mem_insert.mp hxB with h1 | h1
    · exact absurd h1 hxh
    · exact h1
  have := congrFun hg.2 ⟨x.1, hx⟩
  simpa [resSub] using this

/-- **Typical extensions, one map.** Every `φ' ∈ Φ_𝒴(U ∖ {h})` with `φ'|_{V(𝒩_h)} ∈ 𝒯` has at
least `(1 - ε) · stepFactor - c s` extensions in `𝓔_all(U)`: each extension of
`φ'|_{V(𝒩_h)}` to `ℬ` whose value at `h` avoids `φ'(U ∖ {h})` (at most `|U ∖ {h}| < m ≤ c s`
exclusions) glues with `φ'` to a copy of `(∂H)[U]`, since every face containing `h` lies in
`V(ℬ)` (`face_subset_ball`), and distinct values at `h` give distinct extensions. -/
lemma caseC_fiber_lower {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c ε : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (φ : {x // x ∈ U.erase h} → Fin N) (hφ : φ ∈ caseCGood cls G ψ H 𝒴 d s ε U h) :
    (1 - ε) * stepFactor r d s H U h - c * s ≤
      ({f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ}.ncard : ℝ) := by
  classical
  obtain ⟨hφP, hφT⟩ := hφ
  have hhC : h ∈ ballSet H U h := Finset.mem_insert_self _ _
  have hCU := ballSet_subset H U h hh
  have hChU := ballErase_sub H hh
  set Ext := ExtTo (cls := cls) G ψ (bdry H) (nbrSet_subset_ball H U h)
    (resSub (nbrSet_subset_erase H U h) φ) with hExt
  have hext' : (1 - ε) * stepFactor r d s H U h ≤ (Ext.ncard : ℝ) := by
    have := hφT
    unfold caseCTypical at this
    rw [abs_le] at this
    linarith [this.1]
  set Vals := (fun g : {x // x ∈ ballSet H U h} → Fin N => g ⟨h, hhC⟩) '' Ext with hVals
  have hEV : Ext.ncard ≤ Vals.ncard := by
    refine Set.ncard_le_ncard_of_injOn _ (fun g hg => ⟨g, hg, rfl⟩) ?_ (Set.toFinite _)
    intro g₁ hg₁ g₂ hg₂ heq
    have hg₁' := (extTo_transfer hh φ hg₁).2
    have hg₂' := (extTo_transfer hh φ hg₂).2
    funext x
    by_cases hxh : x.1 = h
    · have : x = ⟨h, hhC⟩ := Subtype.ext hxh
      rw [this]; exact heq
    · have hx' : x.1 ∈ (ballSet H U h).erase h := Finset.mem_erase.mpr ⟨hxh, x.2⟩
      have e1 := congrFun hg₁' ⟨x.1, hx'⟩
      have e2 := congrFun hg₂' ⟨x.1, hx'⟩
      simp only [resSub] at e1 e2
      exact e1.trans e2.symm
  have hVG : (Vals.ncard : ℝ) ≤ ((Vals \ Set.range φ).ncard : ℝ) + m := by
    have h1 := Set.ncard_le_ncard_sdiff_add_ncard Vals (Set.range φ) (Set.toFinite _)
    have h2 := ncard_range_le_card φ
    have h3 : (U.erase h).card ≤ m := by
      simpa using Finset.card_le_univ (U.erase h)
    have : Vals.ncard ≤ (Vals \ Set.range φ).ncard + m := by omega
    exact_mod_cast this
  have hGF : (Vals \ Set.range φ).ncard ≤
      {f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (glue U h φ) (fun v hv => ?_)
      ((glue_injective_v U hh φ).injOn) (Set.toFinite _)
    obtain ⟨⟨g, hg, rfl⟩, hvr⟩ := hv
    refine ⟨⟨glue_mem_copies hhC hCU ball_loc hChU hφP.1 (extTo_transfer hh φ hg) hvr, ?_⟩,
      resErase_glue U h φ _⟩
    rw [resErase_glue]; exact hφP
  have hm := hB.hm
  have e1 : ((Ext.ncard : ℕ) : ℝ) ≤ Vals.ncard := by exact_mod_cast hEV
  have e2 : (((Vals \ Set.range φ).ncard : ℕ) : ℝ) ≤
      {f | f ∈ Eall cls G ψ H 𝒴 U h ∧ resErase U h f = φ}.ncard := by exact_mod_cast hGF
  linarith

/-- **Typical extensions, summed** over the good maps (`ncard_ge_of_fiber` +
`caseC_fiber_lower`). -/
lemma caseC_typical_sum {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c ε : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) :
    ((1 - ε) * stepFactor r d s H U h - c * s) *
        ((caseCGood cls G ψ H 𝒴 d s ε U h).ncard : ℝ) ≤
      ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) :=
  ncard_ge_of_fiber _ _ (resErase U h) _ fun φ hφ => caseC_fiber_lower hB U h hh φ hφ

end CubicSize
