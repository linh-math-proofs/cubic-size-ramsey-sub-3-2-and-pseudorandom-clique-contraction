module

public import EmbedCaseB

@[expose] public section

/-! # EmbedCaseBAux: structural lemmas for Case (b) of Proposition 3.1

Section 3.2 of the source proof, Case (b).  Let `𝒞` be the component of `h` in `J = (∂H)[U]`,
`V(𝒞) = compOf H U h`, `𝒞_h = 𝒞 - h` and `𝒟 = J - 𝒞 = (∂H)[U ∖ V(𝒞)]`.

* Component locality (`mem_comp_of_edge`, `stepExp_comp`): every edge of `∂H` inside `U`
  through a vertex of `V(𝒞)` lies in `V(𝒞)`; hence `e_i(J) - e_i(J_h) = e_i(𝒞) - e_i(𝒞_h)`.
* Splitting (`edgesIn_split`): `e_i(J_h) - e_i(𝒟) = e_i(𝒞_h)`, i.e. `J_h = 𝒞_h ⊔ 𝒟`.
* Telescoping (`sigma_telescopeB`): inequality (3.1) on strict subsets of `U` iterated from
  `V(𝒟)` up to `W ⊇ V(𝒟)`.
* Gluing (`glue`, `glue_mem_copies`): a map on `U ∖ {h}` together with the image of `h` under an
  extension of its restriction to `V(𝒞_h)` is a copy of `(∂H)[U]`.
* Double counting (`card_mul_le_of_fiber`).
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Elementary facts on `∂H` and `edgesIn` -/

/-- Two vertices of an edge of `∂H` are equal or lie in a common edge of `H`. -/
lemma bdry_pair {H : Finset (Finset (Fin m))} {i : ℕ} {e : Finset (Fin m)} (he : e ∈ bdry H i)
    {x y : Fin m} (hx : x ∈ e) (hy : y ∈ e) : x = y ∨ ∃ f ∈ H, x ∈ f ∧ y ∈ f := by
  unfold bdry at he
  split_ifs at he with hi
  · left
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp he
    rw [Finset.mem_singleton] at hx hy
    rw [hx, hy]
  · obtain ⟨-, f, hf, hef⟩ := he
    exact Or.inr ⟨f, hf, hef hx, hef hy⟩

/-- Edges of `∂H` at level `i ≥ 1` are nonempty. -/
lemma bdry_nonempty {H : Finset (Finset (Fin m))} {i : ℕ} (hi : 1 ≤ i) {e : Finset (Fin m)}
    (he : e ∈ bdry H i) : e.Nonempty := by
  unfold bdry at he
  split_ifs at he with h1
  · exact Finset.card_pos.mp (by rw [he]; omega)
  · exact Finset.card_pos.mp (by rw [he.1]; omega)

/-- Monotonicity of `e_i(K[·])`. -/
lemma edgesIn_monoB (K : ℕ → Set (Finset (Fin m))) (i : ℕ) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) : edgesIn K i A ≤ edgesIn K i B := by
  unfold edgesIn
  exact Set.ncard_le_ncard (fun e he => ⟨he.1, he.2.trans hAB⟩) (Set.toFinite _)

/-- `e_i(K[B]) - e_i(K[A])` counts the `i`-edges inside `B` not inside `A` (`A ⊆ B`). -/
lemma edgesIn_sub (K : ℕ → Set (Finset (Fin m))) (i : ℕ) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) :
    edgesIn K i B - edgesIn K i A = {e | e ∈ K i ∧ e ⊆ B ∧ ¬ e ⊆ A}.ncard := by
  unfold edgesIn
  have hsub : {e | e ∈ K i ∧ e ⊆ A} ⊆ {e | e ∈ K i ∧ e ⊆ B} :=
    fun e he => ⟨he.1, he.2.trans hAB⟩
  rw [← Set.ncard_sdiff hsub (Set.toFinite _)]
  congr 1
  ext e
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  tauto

/-! ## Components -/

lemma mem_compOf {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h y : Fin m} :
    y ∈ compOf H U h ↔ y ∈ U ∧ Relation.ReflTransGen (adj2 H U) h y := by
  unfold compOf
  simp only [Finset.mem_filter]

lemma compOf_subset (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    compOf H U h ⊆ U := fun _ hy => (mem_compOf.mp hy).1

lemma self_mem_compOf (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) : h ∈ compOf H U h :=
  mem_compOf.mpr ⟨hh, Relation.ReflTransGen.refl⟩

/-- Component locality: an edge of `∂H` inside `U` meeting `V(𝒞)` lies inside `V(𝒞)`. -/
lemma sub_comp_of_edge {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m} {i : ℕ}
    {e : Finset (Fin m)} (he : e ∈ bdry H i) (heU : e ⊆ U) {x : Fin m} (hxe : x ∈ e)
    (hxC : x ∈ compOf H U h) : e ⊆ compOf H U h := by
  intro y hy
  rcases bdry_pair he hxe hy with rfl | ⟨f, hf, hxf, hyf⟩
  · exact hxC
  · by_cases hxy : x = y
    · rw [← hxy]; exact hxC
    · refine mem_compOf.mpr ⟨heU hy, ?_⟩
      exact (mem_compOf.mp hxC).2.tail ⟨heU hxe, heU hy, hxy, f, hf, hxf, hyf⟩

/-- `e_i(J) - e_i(J_h) = e_i(𝒞) - e_i(𝒞_h)`. -/
lemma stepExp_comp (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (i : ℕ) :
    edgesIn (bdry H) i U - edgesIn (bdry H) i (U.erase h) =
      edgesIn (bdry H) i (compOf H U h) - edgesIn (bdry H) i ((compOf H U h).erase h) := by
  rw [edgesIn_sub _ _ (Finset.erase_subset _ _), edgesIn_sub _ _ (Finset.erase_subset _ _)]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  have key : ∀ e : Finset (Fin m), ∀ A : Finset (Fin m), e ⊆ A → (¬ e ⊆ A.erase h ↔ h ∈ e) :=
    fun e A heA => by
      constructor
      · intro hn
        by_contra hhe
        exact hn (fun x hx => Finset.mem_erase.mpr ⟨fun hxh => hhe (hxh ▸ hx), heA hx⟩)
      · intro hhe hsub
        exact (Finset.mem_erase.mp (hsub hhe)).1 rfl
  constructor
  · rintro ⟨he, heU, hn⟩
    have hhe := (key e U heU).mp hn
    have heC := sub_comp_of_edge he heU hhe (self_mem_compOf H hh)
    exact ⟨he, heC, (key e _ heC).mpr hhe⟩
  · rintro ⟨he, heC, hn⟩
    have hhe := (key e _ heC).mp hn
    have heU := heC.trans (compOf_subset H U h)
    exact ⟨he, heU, (key e U heU).mpr hhe⟩

/-- `J_h = 𝒞_h ⊔ 𝒟`: `e_i(J_h) - e_i(𝒟) = e_i(𝒞_h)` for `i ≥ 1`. -/
lemma edgesIn_split (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) {i : ℕ} (hi : 1 ≤ i) :
    edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ compOf H U h) =
      edgesIn (bdry H) i ((compOf H U h).erase h) := by
  have hDU : U \ compOf H U h ⊆ U.erase h := fun x hx => by
    obtain ⟨hxU, hxC⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun hxh => hxC (by rw [hxh]; exact self_mem_compOf H hh), hxU⟩
  rw [edgesIn_sub _ _ hDU]
  unfold edgesIn
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, heU', hn⟩
    have heU : e ⊆ U := heU'.trans (Finset.erase_subset _ _)
    obtain ⟨x, hxe, hxD⟩ := Finset.not_subset.mp hn
    have hxC : x ∈ compOf H U h := by
      by_contra hc
      exact hxD (Finset.mem_sdiff.mpr ⟨heU hxe, hc⟩)
    have heC := sub_comp_of_edge he heU hxe hxC
    refine ⟨he, fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (heU' hy)).1, heC hy⟩⟩
  · rintro ⟨he, heCh⟩
    refine ⟨he, fun y hy => ?_, ?_⟩
    · obtain ⟨hyh, hyC⟩ := Finset.mem_erase.mp (heCh hy)
      exact Finset.mem_erase.mpr ⟨hyh, compOf_subset H U h hyC⟩
    · obtain ⟨x, hx⟩ := bdry_nonempty hi he
      intro hsub
      exact (Finset.mem_sdiff.mp (hsub hx)).2 (Finset.mem_of_mem_erase (heCh hx))

/-! ## Telescoping (3.1) -/

/-- Iterating (3.1) from `D` up to `W` (`D ⊆ W ⊆ U'`, every `W ⊆ U'` satisfying (3.1)):
`σ(W) ≥ (1 - α')^{|W∖D|} s^{|W∖D|} ∏_i d_i^{e_i(W) - e_i(D)} σ(D)`. -/
lemma sigma_telescopeB {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {d : ℕ → ℝ} {s : ℕ} {α' : ℝ} (hα : α' ≤ 1) (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i)
    {U' D : Finset (Fin m)} (IH : ∀ W ⊆ U', Step31 cls G ψ H 𝒴 d s α' W) :
    ∀ n : ℕ, ∀ W : Finset (Fin m), D ⊆ W → W ⊆ U' → (W \ D).card = n →
      (1 - α') ^ n * ((s : ℝ) ^ n * ∏ i ∈ Finset.Icc 2 r,
          d i ^ (edgesIn (bdry H) i W - edgesIn (bdry H) i D)) *
        (sigma cls G ψ H 𝒴 D : ℝ) ≤ (sigma cls G ψ H 𝒴 W : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro W hDW _ hn
    have hWD : W = D := by
      apply Finset.Subset.antisymm _ hDW
      intro x hx
      by_contra hxD
      have : x ∈ W \ D := Finset.mem_sdiff.mpr ⟨hx, hxD⟩
      rw [Finset.card_eq_zero.mp hn] at this
      exact Finset.notMem_empty x this
    subst hWD
    simp
  | succ n ih =>
    intro W hDW hWU hn
    obtain ⟨x, hx⟩ : (W \ D).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hxW, hxD⟩ := Finset.mem_sdiff.mp hx
    have hDW' : D ⊆ W.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hyx => hxD (hyx ▸ hy), hDW hy⟩
    have hW'U : W.erase x ⊆ U' := (Finset.erase_subset _ _).trans hWU
    have hn' : (W.erase x \ D).card = n := by
      have : W.erase x \ D = (W \ D).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hx, hn]; rfl
    have hstep := IH W hWU x hxW
    have hrec := ih (W.erase x) hDW' hW'U hn'
    have hprod : ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i W - edgesIn (bdry H) i D) =
        (∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i W - edgesIn (bdry H) i (W.erase x))) *
        ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (W.erase x) - edgesIn (bdry H) i D) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      have h1 := edgesIn_monoB (bdry H) i hDW'
      have h2 := edgesIn_monoB (bdry H) i (Finset.erase_subset x W)
      omega
    have hA : 0 ≤ (1 - α') * stepFactor r d s H W x := by
      refine mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) ?_)
      exact Finset.prod_nonneg fun i hi => by
        obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hi
        exact pow_nonneg (hd i h2 h3).le _
    calc (1 - α') ^ (n + 1) * ((s : ℝ) ^ (n + 1) * ∏ i ∈ Finset.Icc 2 r,
          d i ^ (edgesIn (bdry H) i W - edgesIn (bdry H) i D)) * (sigma cls G ψ H 𝒴 D : ℝ)
        = (1 - α') * stepFactor r d s H W x * ((1 - α') ^ n * ((s : ℝ) ^ n *
            ∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (W.erase x) -
              edgesIn (bdry H) i D)) * (sigma cls G ψ H 𝒴 D : ℝ)) := by
          rw [hprod, stepFactor]; ring
      _ ≤ (1 - α') * stepFactor r d s H W x * (sigma cls G ψ H 𝒴 (W.erase x) : ℝ) :=
          mul_le_mul_of_nonneg_left hrec hA
      _ ≤ _ := hstep

/-! ## Gluing a vertex image onto a map on `U ∖ {h}` -/

/-- `glue U h φ' v`: the map on `U` that is `φ'` on `U ∖ {h}` and sends `h` to `v`. -/
def glue (U : Finset (Fin m)) (h : Fin m) (φ' : {x // x ∈ U.erase h} → Fin N) (v : Fin N) :
    {x // x ∈ U} → Fin N :=
  fun x => if hx : x.1 = h then v else φ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩

lemma resErase_glue (U : Finset (Fin m)) (h : Fin m) (φ' : {x // x ∈ U.erase h} → Fin N)
    (v : Fin N) : resErase U h (glue U h φ' v) = φ' := by
  funext x
  have hx : x.1 ≠ h := (Finset.mem_erase.mp x.2).1
  simp [resErase, glue, hx]

lemma glue_injective_v (U : Finset (Fin m)) {h : Fin m} (hh : h ∈ U)
    (φ' : {x // x ∈ U.erase h} → Fin N) : Function.Injective (glue U h φ') := by
  intro v w hvw
  have := congrFun hvw ⟨h, hh⟩
  simpa [glue] using this

/-- `imageOn` only depends on the values on `e`. -/
lemma imageOn_congr' {S T : Finset (Fin m)} (f : {x // x ∈ S} → Fin N)
    (g : {x // x ∈ T} → Fin N) {e : Finset (Fin m)} (heS : e ⊆ S) (heT : e ⊆ T)
    (hfg : ∀ x (hx : x ∈ e), f ⟨x, heS hx⟩ = g ⟨x, heT hx⟩) :
    imageOn S f e = imageOn T g e := by
  ext y
  rw [mem_imageOn, mem_imageOn]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, heT hx⟩, hx, (hfg x.1 hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, heS hx⟩, hx, hfg x.1 hx⟩

/-- Gluing: if `φ'` is a copy of `(∂H)[U ∖ {h}]`, `g` a copy of `(∂H)[C]` (`h ∈ C ⊆ U`,
`C` closed under edges of `(∂H)[U]` through `h`) extending `φ'|_{C ∖ {h}}`, and `g(h)` is not in
the image of `φ'`, then `glue U h φ' (g h)` is a copy of `(∂H)[U]`. -/
lemma glue_mem_copies {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {U C : Finset (Fin m)} {h : Fin m}
    (hhC : h ∈ C) (hCU : C ⊆ U)
    (hloc : ∀ i e, e ∈ bdry H i → e ⊆ U → h ∈ e → e ⊆ C)
    (hChU : C.erase h ⊆ U.erase h)
    {φ' : {x // x ∈ U.erase h} → Fin N} (hφ : φ' ∈ Copies r cls G ψ (bdry H) (U.erase h))
    {g : {x // x ∈ C} → Fin N}
    (hg : g ∈ ExtTo (cls := cls) G ψ (bdry H) (Finset.erase_subset h C) (resSub hChU φ'))
    (hv : g ⟨h, hhC⟩ ∉ Set.range φ') :
    glue U h φ' (g ⟨h, hhC⟩) ∈ Copies r cls G ψ (bdry H) U := by
  obtain ⟨hinj, hcls, hcop⟩ := hφ
  obtain ⟨⟨_, hgcls, hgcop⟩, hres⟩ := hg
  have hagree : ∀ x (hx : x ∈ C), glue U h φ' (g ⟨h, hhC⟩) ⟨x, hCU hx⟩ = g ⟨x, hx⟩ := by
    intro x hx
    by_cases hxh : x = h
    · subst hxh; simp [glue]
    · have := congrFun hres ⟨x, Finset.mem_erase.mpr ⟨hxh, hx⟩⟩
      simp only [resSub] at this
      simp [glue, hxh, this]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 = h <;> by_cases hb : b.1 = h
    · exact Subtype.ext (ha.trans hb.symm)
    · simp only [glue, ha, hb, dite_true, dite_false] at hab
      exact absurd ⟨_, hab.symm⟩ hv
    · simp only [glue, ha, hb, dite_true, dite_false] at hab
      exact absurd ⟨_, hab⟩ hv
    · simp only [glue, ha, hb, dite_false] at hab
      exact Subtype.ext (by simpa using congrArg Subtype.val (hinj hab))
  · intro x
    by_cases hx : x.1 = h
    · simp only [glue, hx, dite_true]
      rw [hgcls]
    · simp only [glue, hx, dite_false]
      exact hcls _
  · intro i hi2 hir e he heU
    by_cases hhe : h ∈ e
    · have heC := hloc i e he heU hhe
      rw [imageOn_congr' _ g heU heC (fun x hx => hagree x (heC hx))]
      exact hgcop i hi2 hir e he heC
    · have heU' : e ⊆ U.erase h := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxh => hhe (hxh ▸ hx), heU hx⟩
      rw [imageOn_congr' _ φ' heU heU' (fun x hx => by
        have hxh : x ≠ h := fun hxh => hhe (hxh ▸ hx)
        simp [glue, hxh])]
      exact hcop i hi2 hir e he heU'

/-! ## Double counting -/

/-- If every `a ∈ T` has at least `k` preimages in `E` under `π`, then `|T| k ≤ |E|`. -/
lemma card_mul_le_of_fiber {α β : Type*} [Finite α] [Finite β] (π : β → α) (E : Set β)
    (T : Set α) (k : ℝ) (hk : ∀ a ∈ T, k ≤ ({b | b ∈ E ∧ π b = a}.ncard : ℝ)) :
    (T.ncard : ℝ) * k ≤ (E.ncard : ℝ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set Es := E.toFinset.filter (fun b => π b ∈ T.toFinset)
  have hfib : Es.card = ∑ a ∈ T.toFinset, (Es.filter (fun b => π b = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb => (Finset.mem_filter.mp hb).2)
  have hEs : Es.card ≤ E.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_filter_le _ _
  have hterm : ∀ a ∈ T.toFinset, k ≤ ((Es.filter (fun b => π b = a)).card : ℝ) := by
    intro a ha
    have h1 := hk a (Set.mem_toFinset.mp ha)
    have h2 : ({b | b ∈ E ∧ π b = a} : Set β).ncard = (Es.filter (fun b => π b = a)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext b
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Es, Finset.mem_filter, Set.mem_toFinset]
      constructor
      · rintro ⟨hb, rfl⟩; exact ⟨⟨hb, Set.mem_toFinset.mp ha⟩, rfl⟩
      · rintro ⟨⟨hb, -⟩, rfl⟩; exact ⟨hb, rfl⟩
    rw [h2] at h1
    exact h1
  calc (T.ncard : ℝ) * k = ∑ _a ∈ T.toFinset, k := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
    _ ≤ ∑ a ∈ T.toFinset, ((Es.filter (fun b => π b = a)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (Es.card : ℝ) := by rw [hfib]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast hEs

/-- `|range φ| ≤ |S|` for a map on `S`. -/
lemma ncard_range_le_card {S : Finset (Fin m)} (φ : {x // x ∈ S} → Fin N) :
    (Set.range φ).ncard ≤ S.card := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Two restrictions determine a map on `A ∪ B`. -/
lemma resSub_pair_injective {S A B : Finset (Fin m)} (hA : A ⊆ S) (hB : B ⊆ S)
    (hcov : ∀ x ∈ S, x ∈ A ∨ x ∈ B) :
    Function.Injective (fun f : {x // x ∈ S} → Fin N => (resSub (N := N) hA f, resSub hB f)) := by
  intro f g hfg
  simp only [Prod.mk.injEq] at hfg
  funext x
  rcases hcov x.1 x.2 with hx | hx
  · exact congrFun hfg.1 ⟨x.1, hx⟩
  · exact congrFun hfg.2 ⟨x.1, hx⟩

end CubicSize
