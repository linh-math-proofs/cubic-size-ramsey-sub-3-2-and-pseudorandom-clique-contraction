module

public import EmbedCaseB

@[expose] public section

/-! # EmbedCaseA: Case (a) of Proposition 3.1

Section 3.2 of the source proof, Case (a): `h` is isolated in `(∂H)[U]`, so the step factor is
`s`, no edge of `H[U]` contains `h`, and every map in `Φ_𝒴(U ∖ {h})` extends in at least
`(1 - α') s` ways.

* `isolated_no_edge`: no set of size `≥ 2` inside `U` and inside an edge of `H` contains `h`.
* `stepFactor_eq_of_isolated`: the step factor equals `s`.
* `edgesInside_erase_of_isolated`: `E(H[U]) = E(H[U ∖ {h}])`.
* `extAt_mem_Phi`: `φ' ∪ {h ↦ v}` lies in `Φ_𝒴(U)` for every admissible `v`.
* `caseA_step`: the counting conclusion `σ(U) ≥ (1 - α') s σ(U ∖ {h})`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Isolation of `h` -/

/-- If `h` is isolated in the 2-section of `(∂H)[U]`, no set `S ⊆ U` of size `≥ 2` lying in
an edge of `H` contains `h`. -/
private lemma isolated_no_edge {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (hC : (compOf H U h).card < 2) {S : Finset (Fin m)} (hSU : S ⊆ U)
    (hhS : h ∈ S) (hS2 : 2 ≤ S.card) (hSe : ∃ e ∈ H, S ⊆ e) : False := by
  classical
  obtain ⟨y, hyS, hyh⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) h
  obtain ⟨e, he, hSe⟩ := hSe
  have hadj : adj2 H U h y := ⟨hh, hSU hyS, fun h' => hyh h'.symm, e, he, hSe hhS, hSe hyS⟩
  have hsub : ({h, y} : Finset (Fin m)) ⊆ compOf H U h := by
    intro x hx
    simp only [compOf, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hh, Relation.ReflTransGen.refl⟩
    · exact ⟨hSU hyS, Relation.ReflTransGen.single hadj⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (fun h' => hyh h'.symm)] at this
  omega

/-- Every `i`-set (`i ≥ 2`) of `∂H` inside `U` avoids `h`. -/
private lemma bdry_sub_erase {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (hC : (compOf H U h).card < 2) {i : ℕ} (hi : 2 ≤ i) {e : Finset (Fin m)}
    (he : e ∈ bdry H i) (heU : e ⊆ U) : e ⊆ U.erase h := by
  have hi1 : i ≠ 1 := by omega
  simp only [bdry, hi1, ite_false, Set.mem_ofPred_eq] at he
  obtain ⟨hc, hex⟩ := he
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, heU hx⟩
  rintro rfl
  exact isolated_no_edge hh hC heU hx (by omega) hex

/-- In Case (a) the step factor is `s`. -/
private lemma stepFactor_eq_of_isolated {H : Finset (Finset (Fin m))} {U : Finset (Fin m)}
    {h : Fin m} (hh : h ∈ U) (hC : (compOf H U h).card < 2) (d : ℕ → ℝ) (s : ℕ) :
    stepFactor r d s H U h = s := by
  unfold stepFactor
  rw [Finset.prod_eq_one, mul_one]
  intro i hi
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have : edgesIn (bdry H) i U = edgesIn (bdry H) i (U.erase h) := by
    unfold edgesIn
    congr 1
    ext e
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, heU⟩ => ⟨he, bdry_sub_erase hh hC hi2 he heU⟩,
      fun ⟨he, heU⟩ => ⟨he, heU.trans (Finset.erase_subset h U)⟩⟩
  rw [this, Nat.sub_self, pow_zero]

/-- In Case (a), `E(H[U]) = E(H[U ∖ {h}])`. -/
private lemma edgesInside_erase_of_isolated {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    (hψ : IsPartite ψ H) (hr : 3 ≤ r) {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    (hC : (compOf H U h).card < 2) : edgesInside H U = edgesInside H (U.erase h) := by
  unfold edgesInside
  refine Finset.filter_congr (fun e he => ⟨fun heU x hx => ?_, fun heU => heU.trans
    (Finset.erase_subset h U)⟩)
  refine Finset.mem_erase.mpr ⟨?_, heU hx⟩
  rintro rfl
  exact isolated_no_edge hh hC heU hx (by rw [(hψ e he).1]; omega) ⟨e, he, subset_refl e⟩

/-! ## One-point extensions -/

/-- The extension `φ' ∪ {h ↦ v}` of a map defined on `U ∖ {h}`. -/
private noncomputable def extAt (U : Finset (Fin m)) (h : Fin m)
    (φ' : {x // x ∈ U.erase h} → Fin N) (v : Fin N) : {x // x ∈ U} → Fin N :=
  fun x => if hx : x.1 = h then v else φ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

private lemma resErase_extAt (U : Finset (Fin m)) (h : Fin m)
    (φ' : {x // x ∈ U.erase h} → Fin N) (v : Fin N) : resErase U h (extAt U h φ' v) = φ' := by
  funext x
  simp [resErase, extAt, Finset.ne_of_mem_erase x.2]

private lemma extAt_at (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (φ' : {x // x ∈ U.erase h} → Fin N) (v : Fin N) : extAt U h φ' v ⟨h, hh⟩ = v := by
  simp [extAt]

/-- Images of sets avoiding `h` are unchanged by the extension. -/
private lemma imageOn_extAt (U : Finset (Fin m)) (h : Fin m)
    (φ' : {x // x ∈ U.erase h} → Fin N) (v : Fin N) {e : Finset (Fin m)}
    (he : e ⊆ U.erase h) : imageOn U (extAt U h φ' v) e = imageOn (U.erase h) φ' e := by
  rw [← imageOn_restrict (Finset.erase_subset h U) (extAt U h φ' v) he]
  congr 1
  exact resErase_extAt U h φ' v

/-- `φ' ∪ {h ↦ v} ∈ Φ_𝒴(U)` whenever `φ' ∈ Φ_𝒴(U ∖ {h})`, `v` lies in class `ψ h` and `v`
is not in the image of `φ'`. -/
private lemma extAt_mem_Phi {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    (hψ : IsPartite ψ H) (hr : 3 ≤ r) {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    (hC : (compOf H U h).card < 2) {φ' : {x // x ∈ U.erase h} → Fin N}
    (hφ : φ' ∈ Phi cls G ψ H 𝒴 (U.erase h)) {v : Fin N} (hv : cls v = ψ h)
    (hvn : ∀ x, φ' x ≠ v) : extAt U h φ' v ∈ Phi cls G ψ H 𝒴 U := by
  classical
  obtain ⟨⟨hinj, hcls, hcop⟩, hav⟩ := hφ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a.1 = h <;> by_cases hb : b.1 = h <;> simp only [extAt, ha, hb, dite_true,
      dite_false] at hab
    · exact Subtype.ext (ha.trans hb.symm)
    · exact absurd hab.symm (hvn _)
    · exact absurd hab (hvn _)
    · have := hinj hab
      exact Subtype.ext (by simpa using congrArg Subtype.val this)
  · intro x
    by_cases hx : x.1 = h
    · simp only [extAt, hx, dite_true]; rw [hv]
    · simp only [extAt, hx, dite_false]; exact hcls _
  · intro i hi2 hir e he heU
    have he' := bdry_sub_erase hh hC hi2 he heU
    rw [imageOn_extAt U h φ' v he']
    exact hcop i hi2 hir e he he'
  · intro Y hY hne hsub
    refine hav Y hY hne (hsub.trans ?_)
    rw [edgesInside_erase_of_isolated hψ hr hh hC]
    intro z hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨e, he, rfl⟩ := hz
    refine ⟨e, he, ?_⟩
    rw [imageOn_extAt U h φ' v (Finset.mem_filter.mp he).2]

/-! ## Counting -/

private lemma ncard_eq_filter_card {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] :
    S.ncard = (Finset.univ.filter (fun x => x ∈ S)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- `σ(U) ≥ (s - (|U| - 1)) σ(U ∖ {h})` in Case (a). -/
private lemma sigma_ge_mul {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {s : ℕ} (hcls : ClassesOfSize cls s) (hψ : IsPartite ψ H) (hr : 3 ≤ r)
    {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U) (hC : (compOf H U h).card < 2) :
    sigma cls G ψ H 𝒴 (U.erase h) * (s - (U.card - 1)) ≤ sigma cls G ψ H 𝒴 U := by
  classical
  set P := Finset.univ.filter (fun f => f ∈ Phi cls G ψ H 𝒴 (U.erase h)) with hP
  set T := Finset.univ.filter (fun f => f ∈ Phi cls G ψ H 𝒴 U) with hT
  set C := Finset.univ.filter (fun v : Fin N => cls v = ψ h) with hCdef
  let A : ({x // x ∈ U.erase h} → Fin N) → Finset (Fin N) :=
    fun φ' => C \ Finset.univ.image φ'
  have hσ' : sigma cls G ψ H 𝒴 (U.erase h) = P.card := by
    unfold sigma; rw [hP]; convert ncard_eq_filter_card (Phi cls G ψ H 𝒴 (U.erase h))
  have hσ : sigma cls G ψ H 𝒴 U = T.card := by
    unfold sigma; rw [hT]; convert ncard_eq_filter_card (Phi cls G ψ H 𝒴 U)
  have hCcard : C.card = s := by
    have := hcls (ψ h)
    rw [ncard_eq_filter_card] at this
    simpa [hCdef] using this
  have hA : ∀ φ' ∈ P, s - (U.card - 1) ≤ (A φ').card := by
    intro φ' _
    have h1 := Finset.le_card_sdiff (Finset.univ.image φ') C
    have h2 : (Finset.univ.image φ').card ≤ U.card - 1 := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem hh]
    show s - (U.card - 1) ≤ (C \ Finset.univ.image φ').card
    omega
  have hQ : P.card * (s - (U.card - 1)) ≤ (P.sigma A).card := by
    rw [Finset.card_sigma]
    have := Finset.card_nsmul_le_sum P (fun φ' => (A φ').card) _ hA
    simpa [smul_eq_mul] using this
  have hinj : (P.sigma A).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p => extAt U h p.1 p.2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [hP, Finset.mem_filter] at hp1
      simp only [A, Finset.mem_sdiff, hCdef, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, not_exists] at hp2
      rw [hT, Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, extAt_mem_Phi hψ hr hh hC hp1.2 hp2.1 hp2.2⟩
    · intro p _ q _ hpq
      have hpq : extAt U h p.1 p.2 = extAt U h q.1 q.2 := hpq
      have e1 : p.1 = q.1 := by
        rw [← resErase_extAt U h p.1 p.2, ← resErase_extAt U h q.1 q.2, hpq]
      have e2 : p.2 = q.2 := by
        rw [← extAt_at U h hh p.1 p.2, ← extAt_at U h hh q.1 q.2, hpq]
      exact Sigma.ext e1 (heq_of_eq e2)
  rw [hσ', hσ]
  omega

/-! ## Case (a) -/

/-- **Case (a)**: `h` is isolated in `(∂H)[U]` (`|𝒞| = 1`).  Then `e_i` is unchanged, so the
step factor is `s`, `E(H[U]) = E(H[U ∖ {h}])`, and each `φ' ∈ Φ_𝒴(U ∖ {h})` extends to at
least `s - |U ∖ {h}| ≥ (1 - α') s` maps in `Φ_𝒴(U)` (class `ψ h` has `s` vertices, of which at
most `v(H) ≤ c s ≤ α' s` are used). -/
lemma caseA_step {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) (hC : (compOf H U h).card < 2) :
    (1 - α') * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) ≤
      (sigma cls G ψ H 𝒴 U : ℝ) := by
  rw [stepFactor_eq_of_isolated hh hC d s]
  have hmain := sigma_ge_mul (G := G) (𝒴 := 𝒴) hB.hcls hB.hψ hB.hr hh hC
  have hmainR : ((sigma cls G ψ H 𝒴 (U.erase h) : ℕ) : ℝ) * ((s - (U.card - 1) : ℕ) : ℝ) ≤
      (sigma cls G ψ H 𝒴 U : ℝ) := by exact_mod_cast hmain
  -- `βmin ≤ 1`
  have hβ1 : βmin r Δ d α' ≤ 1 := by
    unfold βmin
    have hα1 : 1 - α' ≤ 1 := by linarith [hB.hα']
    have hdr := hB.hd r (by linarith [hB.hr] : 2 ≤ r) le_rfl
    have hp1 : d r ^ Δ ≤ 1 := pow_le_one₀ hdr.1.le hdr.2
    have hp2 : ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i hi => ?_) (fun i hi => ?_)
      · have := hB.hd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le
        exact pow_nonneg this.1.le _
      · have := hB.hd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le
        exact pow_le_one₀ this.1.le this.2
    have hp2' : 0 ≤ ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) :=
      Finset.prod_nonneg (fun i hi => pow_nonneg (hB.hd i (Finset.mem_Ico.mp hi).1
        (Finset.mem_Ico.mp hi).2.le).1.le _)
    have hp1' : 0 ≤ d r ^ Δ := pow_nonneg hdr.1.le _
    by_cases hα : 1 - α' ≤ 0
    · have : (1 - α') * d r ^ Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα hp1'
      nlinarith
    · push Not at hα
      calc (1 - α') * d r ^ Δ * ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1))
          ≤ 1 * 1 * 1 := by
            gcongr
        _ = 1 := by norm_num
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hβpos : 0 < βmin r Δ d α' * s := by linarith [hB.hs]
  have hβ0 : 0 ≤ βmin r Δ d α' := by
    by_contra hneg
    push Not at hneg
    nlinarith
  -- `|U| ≤ α' s`
  have hU : (U.card : ℝ) ≤ α' * s := by
    have h1 : (U.card : ℝ) ≤ m := by
      have := Finset.card_le_univ U
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : c * s ≤ α' / 8 * βmin r Δ d α' * s := mul_le_mul_of_nonneg_right hB.hc hs0
    have h3 : α' / 8 * βmin r Δ d α' * s ≤ α' * s := by
      have : α' / 8 * βmin r Δ d α' ≤ α' := by nlinarith [hB.hα']
      exact mul_le_mul_of_nonneg_right this hs0
    linarith [hB.hm]
  have hk : (1 - α') * s ≤ ((s - (U.card - 1) : ℕ) : ℝ) := by
    have e1 : (s : ℝ) ≤ ((s - (U.card - 1) : ℕ) : ℝ) + ((U.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast le_tsub_add
    have e2 : ((U.card - 1 : ℕ) : ℝ) ≤ U.card := by exact_mod_cast Nat.sub_le _ _
    linarith
  have hσ0 : (0 : ℝ) ≤ (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) := Nat.cast_nonneg _
  calc (1 - α') * (s : ℝ) * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ)
      ≤ ((s - (U.card - 1) : ℕ) : ℝ) * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) :=
        mul_le_mul_of_nonneg_right hk hσ0
    _ ≤ _ := by rw [mul_comm]; exact hmainR

end CubicSize
