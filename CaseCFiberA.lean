module

public import CaseCDefs
public import CaseCShellEdges
public import CaseCCount

@[expose] public section

/-! # CaseCFiberA: the crude fibre bound and the 3-shell decomposition of a fibre

Section 3.2 of the source proof, Case (c), with `U' = U ∖ {h}`, `Δ_cx = Δ 2^r`:

* `fiberN_le_minus`: for every copy `N_h` of `𝒩_h`,
  `|N_h →_𝒴 J_h| · |𝒩_h|_G ≤ 2 / ∏_{i=2}^r d_i^{Δ_cx^2} · σ(U')`
  (hereditary restriction to `V(J_h^-) = U ∖ B_1`, telescoping (3.1) from `V(J_h^-)` to `U'`
  and the counting lemma for `𝒩_h`);
* `fiberN_le_sum`: `|N_h →_𝒴 J_h| ≤ ∑_{N_h^*} |N_h ∪ N_h^* → ℱ| · |N_h^* →_𝒴 J_h^*|`
  (restriction to `V(ℱ)` and `V(J_h^*)`, which cover `U'`).
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-! ## Covering lemmas for the shells -/

/-- `U ∖ {h} = V(𝒩_h) ∪ (U ∖ B_1)`. -/
private lemma cover_minus (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    ∀ x ∈ U.erase h, x ∈ nbrSet H U h ∨ x ∈ U \ distBall H U h 1 := by
  intro x hx
  obtain ⟨hxh, hxU⟩ := Finset.mem_erase.mp hx
  by_cases hb : x ∈ distBall H U h 1
  · left
    rw [← distBall_one_sdiff]
    exact Finset.mem_sdiff.mpr ⟨hb, by simpa using hxh⟩
  · right
    exact Finset.mem_sdiff.mpr ⟨hxU, hb⟩

/-- `V(ℱ) = B_3 ∖ {h} ⊆ U ∖ {h}`. -/
private lemma fSet_subset_erase (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) : fSet H U h ⊆ U.erase h := by
  intro x hx
  obtain ⟨hx3, hxh⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_erase.mpr ⟨by simpa using hxh, distBall_subset H hh 3 hx3⟩

/-- `U ∖ {h} = V(ℱ) ∪ V(J_h^*)`. -/
private lemma cover_sum (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    ∀ x ∈ U.erase h, x ∈ fSet H U h ∨ x ∈ U \ distBall H U h 2 := by
  intro x hx
  obtain ⟨hxh, hxU⟩ := Finset.mem_erase.mp hx
  by_cases hb : x ∈ distBall H U h 2
  · left
    exact Finset.mem_sdiff.mpr ⟨distBall_mono H U h (by norm_num) hb, by simpa using hxh⟩
  · right
    exact Finset.mem_sdiff.mpr ⟨hxU, hb⟩

/-- Two restrictions covering the domain determine the map. -/
private lemma resSub_pair_inj {S A B : Finset (Fin m)} (hA : A ⊆ S) (hB : B ⊆ S)
    (hcov : ∀ x ∈ S, x ∈ A ∨ x ∈ B) {f g : {x // x ∈ S} → Fin N}
    (h1 : resSub hA f = resSub hA g) (h2 : resSub hB f = resSub hB g) : f = g := by
  funext x
  rcases hcov x.1 x.2 with hx | hx
  · exact congrFun h1 ⟨x.1, hx⟩
  · exact congrFun h2 ⟨x.1, hx⟩

/-! ## The crude fibre bound -/

/-- Step (a): `|N_h →_𝒴 J_h| ≤ σ(V(J_h^-))`. -/
private lemma fiberN_le_sigma_minus (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    (fiberN cls G ψ H 𝒴 U h f₀).ncard ≤ sigma cls G ψ H 𝒴 (U \ distBall H U h 1) := by
  unfold sigma
  refine Set.ncard_le_ncard_of_injOn (resSub (star_subset_erase H U h 1))
    (fun φ hφ => Phi_restrict cls G ψ H 𝒴 (star_subset_erase H U h 1) hφ.1) ?_ (Set.toFinite _)
  intro φ₁ h₁ φ₂ h₂ heq
  exact resSub_pair_inj (nbrSet_subset_erase H U h) (star_subset_erase H U h 1)
    (cover_minus H U h) (h₁.2.trans h₂.2.symm) heq

/-- Step (e): `1 + α'/16 ≤ 2 (1 - α')^n` for `n ≤ Δ_cx` and `α' ≤ 1/(4 Δ_cx^5)`. -/
private lemma numeric_factor {Δc n : ℕ} {α' : ℝ} (hΔc : 1 ≤ Δc) (hn : n ≤ Δc) (hα : 0 < α')
    (hα1 : α' ≤ 1 / (4 * (Δc : ℝ) ^ 5)) : 1 + α' / 16 ≤ 2 * (1 - α') ^ n := by
  have hD : (1 : ℝ) ≤ Δc := by exact_mod_cast hΔc
  have hD5 : (Δc : ℝ) ≤ (Δc : ℝ) ^ 5 := by
    calc (Δc : ℝ) = (Δc : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Δc : ℝ) ^ 5 := pow_le_pow_right₀ hD (by norm_num)
  have hpos : (0 : ℝ) < 4 * (Δc : ℝ) ^ 5 := by positivity
  have hαD : α' * (4 * (Δc : ℝ) ^ 5) ≤ 1 := by
    rw [le_div_iff₀ hpos] at hα1; exact hα1
  have hnD : (n : ℝ) ≤ Δc := by exact_mod_cast hn
  have hb := one_add_mul_le_pow (a := -α') (by nlinarith) n
  have h1 : (n : ℝ) * α' ≤ 1 / 4 := by nlinarith
  have h2 : α' ≤ 1 / 4 := by nlinarith
  have : 1 - (n : ℝ) * α' ≤ (1 - α') ^ n := by
    have he : (1 + -α') = 1 - α' := by ring
    rw [he] at hb; linarith
  linarith

/-- Steps (c)–(d): the counting lemma for `𝒩_h`, with `∏ d_i^{e_i(𝒩_h)} ≤ 1`. -/
private lemma copies_nbr_le {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' : ℝ} (hα : 0 ≤ α')
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H)
    (hΔ : 2 ≤ Δ)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5)) (U : Finset (Fin m)) (h : Fin m) :
    ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) ≤
      (1 + α' / 16) * (s : ℝ) ^ (nbrSet H U h).card := by
  have hcard : (nbrSet H U h).card ≤ (Δ * 2 ^ r) ^ 5 := by
    rw [nbrSet_eq_layer_one]
    refine (card_layer_le hψ hdeg U h 1).trans ?_
    have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa using Nat.pow_le_pow_right this (by norm_num : 1 ≤ 5)
  have hc := countsAt_induced hcnt (bdry_isComplex ψ H hψ) (nbrSet H U h) hcard
  set X := (s : ℝ) ^ (nbrSet H U h).card
  set Q := ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (nbrSet H U h)
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i hi => by
    obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_nonneg (hd i h2 hr).1.le _
  have hQ1 : Q ≤ 1 := Finset.prod_le_one₀ (fun i hi => by
    obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_nonneg (hd i h2 hr).1.le _) (fun i hi => by
    obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_le_one₀ (hd i h2 hr).1.le (hd i h2 hr).2)
  have hX0 : 0 ≤ X := by positivity
  have hle := (abs_le.mp hc).2
  have hβ : 0 ≤ 1 + α' / 16 := by linarith
  calc ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ)
      ≤ (1 + α' / 16) * (X * Q) := by linarith
    _ ≤ (1 + α' / 16) * (X * 1) := by gcongr
    _ = (1 + α' / 16) * X := by ring

/-- Step (d): `∏ d_i^{Δ_cx^2} ≤ ∏ d_i^{e_i(U') - e_i(V(J_h^-))}` (E6). -/
private lemma prod_minus_ge {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    {d : ℕ → ℝ} (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hψ : IsPartite ψ H)
    (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (h : Fin m) :
    ∏ i ∈ Finset.Icc 2 r, d i ^ ((Δ * 2 ^ r) ^ 2) ≤
      ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (U.erase h) -
        edgesIn (bdry H) i (U \ distBall H U h 1)) := by
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_nonneg (hd i h2 hr).1.le _
  · obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_le_pow_of_le_one (hd i h2 hr).1.le (hd i h2 hr).2
      (edgesIn_minus_sub_le hψ hdeg U h h2)

/-- **Crude fibre bound** (all copies `N_h`). -/
lemma fiberN_le_minus {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W)
    (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ) *
        ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) ≤
      2 / (∏ i ∈ Finset.Icc 2 r, d i ^ ((Δ * 2 ^ r) ^ 2)) *
        (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) := by
  classical
  set Δc := Δ * 2 ^ r with hΔc
  set n := (nbrSet H U h).card with hn_def
  set M := U \ distBall H U h 1 with hM
  have hd := hB.hd
  have hΔc1 : 1 ≤ Δc := by
    have : 0 < Δ * 2 ^ r := Nat.mul_pos (by have := hB.hΔ; omega) (by positivity)
    omega
  -- telescoping (3.1) from `V(J_h^-)` to `U'`
  have hα1 : α' ≤ 1 := by
    have h4 := hB.hα'1
    have hD : (1 : ℝ) ≤ ((Δc : ℕ) : ℝ) := by exact_mod_cast hΔc1
    have hD5 : (1 : ℝ) ≤ ((Δc : ℕ) : ℝ) ^ 5 := one_le_pow₀ hD
    have : 1 / (4 * ((Δc : ℕ) : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have htel := sigma_telescopeC hd hα1 IH M (U.erase h) (star_subset_erase H U h 1)
    (Finset.erase_ssubset hh)
  have hcardM : (U.erase h).card - M.card = n := by
    have := card_star_add H hh 1
    rw [distBall_one_sdiff, ← hn_def, ← hM] at this
    omega
  unfold teleFactor at htel
  rw [hcardM] at htel
  -- notation
  set σM := (sigma cls G ψ H 𝒴 M : ℝ)
  set σU := (sigma cls G ψ H 𝒴 (U.erase h) : ℝ)
  set C := ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ)
  set A := ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ)
  set P := ∏ i ∈ Finset.Icc 2 r, d i ^ (Δc ^ 2)
  set Q2 := ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (U.erase h) -
        edgesIn (bdry H) i M)
  set X := (s : ℝ) ^ n
  have hP0 : 0 < P := Finset.prod_pos fun i hi => by
    obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
    exact pow_pos (hd i h2 hr).1 _
  have hPQ : P ≤ Q2 := prod_minus_ge hd hB.hψ hB.hdeg U h
  have hA : A ≤ σM := Nat.cast_le.mpr (fiberN_le_sigma_minus cls G ψ H 𝒴 U h f₀)
  have hC : C ≤ (1 + α' / 16) * X := copies_nbr_le hB.hα'.le hd hB.hψ hB.hdeg hB.hΔ hcnt U h
  have hnum : 1 + α' / 16 ≤ 2 * (1 - α') ^ n := by
    have hnle : n ≤ Δc := by
      rw [hn_def, nbrSet_eq_layer_one]
      simpa using card_layer_le hB.hψ hB.hdeg U h 1
    exact numeric_factor hΔc1 hnle hB.hα' (by exact_mod_cast hB.hα'1)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hσM0 : 0 ≤ σM := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by positivity
  have h1α : 0 ≤ (1 - α') ^ n := pow_nonneg (by linarith) _
  calc A * C ≤ σM * ((1 + α' / 16) * X) :=
        mul_le_mul hA hC hC0 hσM0
    _ ≤ σM * (2 * (1 - α') ^ n * X) := by gcongr
    _ = 2 / P * (P * ((1 - α') ^ n * X * σM)) := by
        have hPne : P ≠ 0 := hP0.ne'
        field_simp
    _ ≤ 2 / P * (Q2 * ((1 - α') ^ n * X * σM)) := by gcongr
    _ = 2 / P * ((1 - α') ^ n * X * Q2 * σM) := by ring
    _ ≤ 2 / P * σU := by gcongr

/-- **3-shell decomposition** of a fibre. -/
lemma fiberN_le_sum {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ) ≤
      ∑ g ∈ Finset.univ.filter (· ∈ Copies r cls G ψ (bdry H) (layer H U h 3)),
        ((ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
            (glueOn f₀ g)).ncard : ℝ) * ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) := by
  classical
  have hL3 : layer H U h 3 ⊆ U.erase h := layer_succ_subset H U h 2
  have hF := fSet_subset_erase H hh
  have hS2 := star_subset_erase H U h 2
  refine (ncard_le_sum_fiber (fiberN cls G ψ H 𝒴 U h f₀) (resSub hL3)
    (Finset.univ.filter (· ∈ Copies r cls G ψ (bdry H) (layer H U h 3))) ?_).trans ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact resSub_mem_copies hL3 hφ.1.1
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Nat.cast_mul, ← Set.ncard_prod]
  norm_cast
  refine Set.ncard_le_ncard_of_injOn (fun φ => (resSub hF φ, resSub hS2 φ)) ?_ ?_
    (Set.toFinite _)
  · rintro φ ⟨hφ, hρ⟩
    refine ⟨⟨resSub_mem_copies hF hφ.1.1, ?_⟩, Phi_restrict cls G ψ H 𝒴 hS2 hφ.1, ?_⟩
    · funext x
      unfold glueOn
      split_ifs with hx
      · rw [← hφ.2]; rfl
      · rw [← hρ]; rfl
    · rw [← hρ]; rfl
  · intro φ₁ _ φ₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact resSub_pair_inj hF hS2 (cover_sum H U h) heq.1 heq.2

end CubicSize
