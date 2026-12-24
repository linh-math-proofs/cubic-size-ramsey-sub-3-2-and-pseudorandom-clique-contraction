module

public import EmbedCaseB

@[expose] public section

/-! # EmbedCaseCAux: shells, telescoping and the two counting estimates of Case (c)

Helper layer for Case (c) of Proposition 3.1 (Section 3.2 of the source proof).

* `nbrSet H U h` — the vertex set `V(𝒩_h)` of the distance-one shell of `h` in `(∂H)[U]`;
  `ballSet H U h = {h} ∪ V(𝒩_h)` is the vertex set of `ℬ`.
* `sigma_telescopeC` — telescoping (3.1) along a chain `W ⊆ V ⊂ U`:
  `σ(V) ≥ (1-α')^{|V|-|W|} s^{|V|-|W|} ∏ d_i^{e_i(V) - e_i(W)} σ(W)`.
* `caseCTypical` — the typical copies `𝒯` of `𝒩_h` (extension count into `ℬ` within
  `(1 ± ε_r)` of `s ∏ d_i^{e_i(J) - e_i(J_h)}`).
* `caseC_typical_sum` — every `φ' ∈ Φ_𝒴(U ∖ {h})` restricting into `𝒯` has at least
  `(1 - ε_r) · stepFactor - c s` extensions in `𝓔_all(U)`.
* `caseC_atypical_mass` — at most `2 √ε_r σ(U ∖ {h})` maps `φ' ∈ Φ_𝒴(U ∖ {h})` restrict
  outside `𝒯` (the hereditary CFKO 3-shell estimate).
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Shells -/

/-- `V(𝒩_h)`: the vertices of `U ∖ {h}` adjacent to `h` in the 2-section of `(∂H)[U]`. -/
noncomputable def nbrSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    Finset (Fin m) := by
  classical
  exact (U.erase h).filter (fun y => adj2 H U h y)

/-- `V(ℬ) = {h} ∪ V(𝒩_h)`. -/
noncomputable def ballSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    Finset (Fin m) :=
  insert h (nbrSet H U h)

lemma nbrSet_subset_erase (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    nbrSet H U h ⊆ U.erase h := by
  classical
  unfold nbrSet
  exact Finset.filter_subset _ _

lemma nbrSet_subset_ball (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    nbrSet H U h ⊆ ballSet H U h :=
  Finset.subset_insert _ _

lemma h_not_mem_nbrSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    h ∉ nbrSet H U h := fun hx =>
  (Finset.notMem_erase h U) (nbrSet_subset_erase H U h hx)

lemma ballSet_subset (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (hh : h ∈ U) : ballSet H U h ⊆ U := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hh
  · exact Finset.mem_of_mem_erase (nbrSet_subset_erase H U h hx)

lemma card_ballSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    (ballSet H U h).card = (nbrSet H U h).card + 1 :=
  Finset.card_insert_of_notMem (h_not_mem_nbrSet H U h)

/-- Every face of `(∂H)[U]` (level `i ≥ 2`) containing `h` lies inside `V(ℬ)`. -/
lemma face_subset_ball {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m}
    {i : ℕ} (hi : 2 ≤ i) {S : Finset (Fin m)} (hS : S ∈ bdry H i) (hSU : S ⊆ U)
    (hhS : h ∈ S) : S ⊆ ballSet H U h := by
  classical
  have hi1 : i ≠ 1 := by omega
  simp only [bdry, hi1, ite_false, Set.mem_ofPred_eq] at hS
  obtain ⟨-, e, he, hSe⟩ := hS
  intro y hy
  by_cases hyh : y = h
  · subst hyh; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    unfold nbrSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyh, hSU hy⟩, ?_⟩
    exact ⟨hSU hhS, hSU hy, Ne.symm hyh, e, he, hSe hhS, hSe hy⟩

/-! ## Monotonicity of `e_i` -/

lemma edgesIn_monoC (K : ℕ → Set (Finset (Fin m))) (i : ℕ) {S T : Finset (Fin m)}
    (hST : S ⊆ T) : edgesIn K i S ≤ edgesIn K i T := by
  unfold edgesIn
  exact Set.ncard_le_ncard (fun e he => ⟨he.1, he.2.trans hST⟩) (Set.toFinite _)

private lemma stepFactor_nonneg' {H : Finset (Finset (Fin m))} {d : ℕ → ℝ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (s : ℕ) (U : Finset (Fin m)) (h : Fin m) :
    0 ≤ stepFactor r d s H U h := by
  unfold stepFactor
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi => ?_)
  obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
  exact pow_nonneg (hd i h2 hr).1.le _

/-! ## Telescoping (3.1) -/

/-- The telescoped factor `(1-α')^{|V|-|W|} s^{|V|-|W|} ∏ d_i^{e_i(V) - e_i(W)}`. -/
noncomputable def teleFactor (r : ℕ) (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ)
    (α' : ℝ) (W V : Finset (Fin m)) : ℝ :=
  (1 - α') ^ (V.card - W.card) * (s : ℝ) ^ (V.card - W.card) *
    ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i V - edgesIn (bdry H) i W)

private lemma teleFactor_self (r : ℕ) (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ)
    (α' : ℝ) (V : Finset (Fin m)) : teleFactor r H d s α' V V = 1 := by
  simp [teleFactor]

private lemma teleFactor_step {H : Finset (Finset (Fin m))} {d : ℕ → ℝ} (s : ℕ) (α' : ℝ)
    {W V : Finset (Fin m)} {x : Fin m} (hWV : W ⊆ V.erase x) (hx : x ∈ V) :
    teleFactor r H d s α' W V =
      (1 - α') * stepFactor r d s H V x * teleFactor r H d s α' W (V.erase x) := by
  have hcard : (V.erase x).card + 1 = V.card := Finset.card_erase_add_one hx
  have hWc : W.card ≤ (V.erase x).card := Finset.card_le_card hWV
  have hk : V.card - W.card = ((V.erase x).card - W.card) + 1 := by omega
  unfold teleFactor stepFactor
  rw [hk, pow_succ, pow_succ]
  have hprod : ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i V - edgesIn (bdry H) i W) =
      (∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i V - edgesIn (bdry H) i (V.erase x))) *
      ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (V.erase x) - edgesIn (bdry H) i W) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    have h1 := edgesIn_monoC (bdry H) i hWV
    have h2 := edgesIn_monoC (bdry H) i (Finset.erase_subset x V)
    omega
  rw [hprod]
  ring

/-- **Telescoping (3.1)** along `W ⊆ V ⊂ U`, given (3.1) on every strict subset of `U`. -/
theorem sigma_telescopeC {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {d : ℕ → ℝ} {s : ℕ} {α' : ℝ} (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1)
    (hα'1 : α' ≤ 1) {U : Finset (Fin m)} (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W)
    (W V : Finset (Fin m)) (hWV : W ⊆ V) (hVU : V ⊂ U) :
    teleFactor r H d s α' W V * (sigma cls G ψ H 𝒴 W : ℝ) ≤ (sigma cls G ψ H 𝒴 V : ℝ) := by
  classical
  induction hk : (V \ W).card generalizing V with
  | zero =>
    have hVW : V = W := by
      have : V \ W = ∅ := Finset.card_eq_zero.mp hk
      exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp this) hWV
    subst hVW
    rw [teleFactor_self, one_mul]
  | succ k ih =>
    obtain ⟨x, hx⟩ : (V \ W).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hxV, hxW⟩ := Finset.mem_sdiff.mp hx
    have hWV' : W ⊆ V.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hxW (h ▸ hy), hWV hy⟩
    have hVU' : V.erase x ⊂ U := (Finset.erase_subset x V).trans_ssubset hVU
    have hk' : (V.erase x \ W).card = k := by
      have : V.erase x \ W = (V \ W).erase x := by
        ext y; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hx, hk]; rfl
    have hrec := ih (V.erase x) hWV' hVU' hk'
    have hstep := IH V hVU x hxV
    rw [teleFactor_step s α' hWV' hxV]
    have hA : 0 ≤ (1 - α') * stepFactor r d s H V x :=
      mul_nonneg (by linarith) (stepFactor_nonneg' hd s V x)
    calc (1 - α') * stepFactor r d s H V x * teleFactor r H d s α' W (V.erase x) *
          (sigma cls G ψ H 𝒴 W : ℝ)
        = (1 - α') * stepFactor r d s H V x *
          (teleFactor r H d s α' W (V.erase x) * (sigma cls G ψ H 𝒴 W : ℝ)) := by ring
      _ ≤ (1 - α') * stepFactor r d s H V x * (sigma cls G ψ H 𝒴 (V.erase x) : ℝ) :=
          mul_le_mul_of_nonneg_left hrec hA
      _ ≤ _ := hstep

/-! ## Typical copies of `𝒩_h` and the two counting estimates -/

/-- `𝒯`: copies `N_h` of `𝒩_h` whose number of extensions to `ℬ` is
`(1 ± ε) s ∏ d_i^{e_i(J) - e_i(J_h)}` (the extension target, written through `stepFactor`;
`e_i(ℬ) - e_i(𝒩_h) = e_i(J) - e_i(J_h)` by `face_subset_ball`). -/
def caseCTypical (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ) (ε : ℝ) (U : Finset (Fin m))
    (h : Fin m) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) : Prop :=
  |((ExtTo (cls := cls) G ψ (bdry H) (nbrSet_subset_ball H U h) f₀).ncard : ℝ) -
      stepFactor r d s H U h| ≤ ε * stepFactor r d s H U h

/-- The maps `φ' ∈ Φ_𝒴(U ∖ {h})` with `φ'|_{V(𝒩_h)} ∈ 𝒯`. -/
def caseCGood (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N)))) (d : ℕ → ℝ) (s : ℕ)
    (ε : ℝ) (U : Finset (Fin m)) (h : Fin m) : Set ({x // x ∈ U.erase h} → Fin N) :=
  {φ | φ ∈ Phi cls G ψ H 𝒴 (U.erase h) ∧
    caseCTypical cls G ψ H d s ε U h (resSub (nbrSet_subset_erase H U h) φ)}

/-- The maps `φ' ∈ Φ_𝒴(U ∖ {h})` with `φ'|_{V(𝒩_h)} ∉ 𝒯`. -/
def caseCBad (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N)))) (d : ℕ → ℝ) (s : ℕ)
    (ε : ℝ) (U : Finset (Fin m)) (h : Fin m) : Set ({x // x ∈ U.erase h} → Fin N) :=
  {φ | φ ∈ Phi cls G ψ H 𝒴 (U.erase h) ∧
    ¬ caseCTypical cls G ψ H d s ε U h (resSub (nbrSet_subset_erase H U h) φ)}

/-- `σ(U ∖ {h}) = |good| + |bad|`. -/
lemma sigma_eq_good_add_bad (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (d : ℕ → ℝ) (s : ℕ) (ε : ℝ) (U : Finset (Fin m)) (h : Fin m) :
    sigma cls G ψ H 𝒴 (U.erase h) =
      (caseCGood cls G ψ H 𝒴 d s ε U h).ncard + (caseCBad cls G ψ H 𝒴 d s ε U h).ncard := by
  unfold sigma
  rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext φ
    simp only [caseCGood, caseCBad, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · rw [Set.disjoint_left]
    rintro φ ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1

/-- **Fiber summation.** If every map in `A` has at least `K` preimages in `S` under `ρ`,
then `K · |A| ≤ |S|`. -/
lemma ncard_ge_of_fiber {α β : Type*} [Fintype α] [Fintype β] (S : Set α) (A : Set β)
    (ρ : α → β) (K : ℝ) (hK : ∀ b ∈ A, K ≤ ({a | a ∈ S ∧ ρ a = b}.ncard : ℝ)) :
    K * (A.ncard : ℝ) ≤ (S.ncard : ℝ) := by
  classical
  set Sf : Finset α := Finset.univ.filter (· ∈ S)
  set Af : Finset β := Finset.univ.filter (· ∈ A)
  have hS : S.ncard = Sf.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Sf]
  have hA : A.ncard = Af.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Af]
  have hfib : ∀ b, ({a | a ∈ S ∧ ρ a = b}.ncard) = (Sf.filter (fun a => ρ a = b)).card := by
    intro b
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Sf]
  have hsub : (Sf.filter (fun a => ρ a ∈ Af)).card ≤ Sf.card := Finset.card_filter_le _ _
  have hsum : (Sf.filter (fun a => ρ a ∈ Af)).card =
      ∑ b ∈ Af, ((Sf.filter (fun a => ρ a ∈ Af)).filter (fun a => ρ a = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => (Finset.mem_filter.mp ha).2)
  have hterm : ∀ b ∈ Af, K ≤
      (((Sf.filter (fun a => ρ a ∈ Af)).filter (fun a => ρ a = b)).card : ℝ) := by
    intro b hb
    have hbA : b ∈ A := (Finset.mem_filter.mp hb).2
    have : (Sf.filter (fun a => ρ a ∈ Af)).filter (fun a => ρ a = b) =
        Sf.filter (fun a => ρ a = b) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
    rw [this, ← hfib]
    exact hK b hbA
  have h1 : K * (Af.card : ℝ) ≤
      ∑ b ∈ Af, (((Sf.filter (fun a => ρ a ∈ Af)).filter (fun a => ρ a = b)).card : ℝ) := by
    have := Finset.sum_le_sum hterm
    simpa [mul_comm] using this
  rw [hS, hA]
  have h2 : (∑ b ∈ Af, (((Sf.filter (fun a => ρ a ∈ Af)).filter
      (fun a => ρ a = b)).card : ℝ)) ≤ (Sf.card : ℝ) := by
    rw [← Nat.cast_sum, ← hsum]; exact_mod_cast hsub
  linarith

end CubicSize
