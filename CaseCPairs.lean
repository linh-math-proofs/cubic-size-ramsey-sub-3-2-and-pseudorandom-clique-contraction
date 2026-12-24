module

public import EmbedCaseCAux

@[expose] public section

/-! # CaseCPairs: gluing, level-`top` extensions and elementary map counts

Generic tools for Case (c) of Proposition 3.1 (Section 3.2 of the source proof):

* `ExtToL top`: copies of `K[S]` at levels `≤ top` extending a copy of `K[T]` (`ExtTo` is the
  case `top = r`), and monotonicity of copies in the level `top`;
* `glueOn f g`: the map on `A ∪ B` built from maps on `A` and `B`; for disjoint `A, B` with no
  face of `K` meeting both, two copies with disjoint images glue to a copy (`glueOn_mem_copies`);
* `classMaps_le`, `extToL_le`: there are at most `s^{|S|}` class-respecting maps on `S`
  (classes of size `s`), hence at most `s^{|S| - |T|}` extensions of a fixed map on `T ⊆ S`;
* `overlap_pairs_le`: at most `|A| |B| s^{|A|+|B|-1}` pairs of class-respecting maps on
  disjoint `A`, `B` have intersecting images;
* `ncard_le_sum_fiber`, `ncard_le_mul_of_fiber_le`: fibre-wise upper bounds.
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-! ## Private plumbing -/

/-- `imageOn` only depends on the values on `e`. -/
private lemma imageOn_congrP {S T : Finset (Fin m)} (f : {x // x ∈ S} → Fin N)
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

/-- Two restrictions covering `S` determine a map on `S`. -/
private lemma resSub_pair_injP {S A B : Finset (Fin m)} (hA : A ⊆ S) (hB : B ⊆ S)
    (hcov : ∀ x ∈ S, x ∈ A ∨ x ∈ B) {f g : {x // x ∈ S} → Fin N}
    (h1 : resSub hA f = resSub hA g) (h2 : resSub hB f = resSub hB g) : f = g := by
  funext x
  rcases hcov x.1 x.2 with hx | hx
  · exact congrFun h1 ⟨x.1, hx⟩
  · exact congrFun h2 ⟨x.1, hx⟩

/-! ## Extensions at a general level -/

/-- Copies of `K[S]` at levels `≤ top` extending a map `f₀` on `T ⊆ S`. -/
def ExtToL (top : ℕ) {k : ℕ} {cls : Fin N → Fin k} (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin k) (K : ℕ → Set (Finset (Fin m))) {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) : Set ({x // x ∈ S} → Fin N) :=
  {f | f ∈ Copies top cls G ψ K S ∧ resSub hTS f = f₀}

lemma extTo_eq_extToL {cls : Fin N → Fin r} (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (K : ℕ → Set (Finset (Fin m))) {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) :
    ExtTo (cls := cls) G ψ K hTS f₀ = ExtToL r (cls := cls) G ψ K hTS f₀ := rfl

/-- Copies at levels `≤ top` are copies at levels `≤ top'` for `top' ≤ top`. -/
lemma copies_mono_top {k : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin k} {K : ℕ → Set (Finset (Fin m))} {S : Finset (Fin m)} {top top' : ℕ}
    (h : top' ≤ top) : Copies top cls G ψ K S ⊆ Copies top' cls G ψ K S := by
  rintro f ⟨hinj, hcls, hcop⟩
  exact ⟨hinj, hcls, fun i hi2 hit => hcop i hi2 (hit.trans h)⟩

lemma extToL_mono_top {k : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin k} {K : ℕ → Set (Finset (Fin m))} {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) {top top' : ℕ} (h : top' ≤ top) :
    ExtToL top (cls := cls) G ψ K hTS f₀ ⊆ ExtToL top' (cls := cls) G ψ K hTS f₀ := by
  rintro f ⟨hf, hres⟩
  exact ⟨copies_mono_top h hf, hres⟩

/-- Restricting a copy to a subset gives a copy. -/
lemma resSub_mem_copies {k : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin k} {K : ℕ → Set (Finset (Fin m))} {S T : Finset (Fin m)} {top : ℕ}
    (hTS : T ⊆ S) {f : {x // x ∈ S} → Fin N} (hf : f ∈ Copies top cls G ψ K S) :
    resSub hTS f ∈ Copies top cls G ψ K T := by
  obtain ⟨hinj, hcls, hcop⟩ := hf
  refine ⟨?_, fun x => hcls _, ?_⟩
  · intro a b hab
    have := hinj hab
    exact Subtype.ext (by simpa using congrArg Subtype.val this)
  · intro i hi2 hit e he heT
    rw [imageOn_congrP (resSub hTS f) f heT (heT.trans hTS) (fun x hx => rfl)]
    exact hcop i hi2 hit e he (heT.trans hTS)

/-! ## Gluing two maps -/

/-- The map on `A ∪ B` equal to `f` on `A` and to `g` on `B ∖ A`. -/
noncomputable def glueOn {A B : Finset (Fin m)} (f : {x // x ∈ A} → Fin N)
    (g : {x // x ∈ B} → Fin N) : {x // x ∈ A ∪ B} → Fin N := fun x =>
  if hx : x.1 ∈ A then f ⟨x.1, hx⟩
  else g ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩

lemma resSub_glueOn_left {A B : Finset (Fin m)} (f : {x // x ∈ A} → Fin N)
    (g : {x // x ∈ B} → Fin N) : resSub Finset.subset_union_left (glueOn f g) = f := by
  funext x
  simp [resSub, glueOn, x.2]

lemma resSub_glueOn_right {A B : Finset (Fin m)} (hAB : Disjoint A B)
    (f : {x // x ∈ A} → Fin N) (g : {x // x ∈ B} → Fin N) :
    resSub Finset.subset_union_right (glueOn f g) = g := by
  funext x
  have hx : x.1 ∉ A := Finset.disjoint_right.mp hAB x.2
  simp [resSub, glueOn, hx]

lemma glueOn_injective2 {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    Function.Injective (fun p : ({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N) =>
      glueOn p.1 p.2) := by
  rintro ⟨f, g⟩ ⟨f', g'⟩ h
  simp only at h
  have h1 := congrArg (resSub (N := N) Finset.subset_union_left) h
  have h2 := congrArg (resSub (N := N) Finset.subset_union_right) h
  rw [resSub_glueOn_left, resSub_glueOn_left] at h1
  rw [resSub_glueOn_right hAB, resSub_glueOn_right hAB] at h2
  rw [h1, h2]

/-- Two copies on disjoint `A`, `B` with disjoint images glue to a copy on `A ∪ B`, provided no
face of `K` inside `A ∪ B` meets both `A` and `B`. -/
lemma glueOn_mem_copies {k : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin k} {K : ℕ → Set (Finset (Fin m))} {A B : Finset (Fin m)} {top : ℕ}
    (hAB : Disjoint A B)
    (hsplit : ∀ i, 2 ≤ i → i ≤ top → ∀ e ∈ K i, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B)
    {f : {x // x ∈ A} → Fin N} {g : {x // x ∈ B} → Fin N}
    (hf : f ∈ Copies top cls G ψ K A) (hg : g ∈ Copies top cls G ψ K B)
    (hdisj : Disjoint (Set.range f) (Set.range g)) :
    glueOn f g ∈ Copies top cls G ψ K (A ∪ B) := by
  obtain ⟨hfi, hfc, hfe⟩ := hf
  obtain ⟨hgi, hgc, hge⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 ∈ A <;> by_cases hb : b.1 ∈ A
    · simp only [glueOn, ha, hb, dite_true] at hab
      exact Subtype.ext (by simpa using congrArg Subtype.val (hfi hab))
    · simp only [glueOn, ha, hb, dite_true, dite_false] at hab
      exact absurd hab (Set.disjoint_iff_forall_ne.mp hdisj ⟨_, rfl⟩ ⟨_, rfl⟩)
    · simp only [glueOn, ha, hb, dite_true, dite_false] at hab
      exact absurd hab.symm (Set.disjoint_iff_forall_ne.mp hdisj ⟨_, rfl⟩ ⟨_, rfl⟩)
    · simp only [glueOn, ha, hb, dite_false] at hab
      exact Subtype.ext (by simpa using congrArg Subtype.val (hgi hab))
  · intro x
    by_cases hx : x.1 ∈ A
    · simp only [glueOn, hx, dite_true]; exact hfc _
    · simp only [glueOn, hx, dite_false]; exact hgc _
  · intro i hi2 hit e he heAB
    rcases hsplit i hi2 hit e he heAB with heA | heB
    · rw [imageOn_congrP (glueOn f g) f heAB heA (fun x hx => by simp [glueOn, heA hx])]
      exact hfe i hi2 hit e he heA
    · rw [imageOn_congrP (glueOn f g) g heAB heB (fun x hx => by
        have : x ∉ A := Finset.disjoint_right.mp hAB (heB hx)
        simp [glueOn, this])]
      exact hge i hi2 hit e he heB

/-! ## Elementary counts -/

/-- At most `s^{|S|}` class-respecting maps on `S` when all classes have size `s`. -/
lemma classMaps_le {k : ℕ} {cls : Fin N → Fin k} {s : ℕ} (hcls : ClassesOfSize cls s)
    (ψ : Fin m → Fin k) (S : Finset (Fin m)) :
    {f : {x // x ∈ S} → Fin N | ∀ x, cls (f x) = ψ x.1}.ncard ≤ s ^ S.card := by
  apply le_of_eq
  have hset : {f : {x // x ∈ S} → Fin N | ∀ x, cls (f x) = ψ x.1} =
      ((Fintype.piFinset (fun x : {x // x ∈ S} =>
        Finset.univ.filter (fun v : Fin N => cls v = ψ x.1)) :
        Finset ({x // x ∈ S} → Fin N)) : Set _) := by
    ext f; simp
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset]
  have hc : ∀ x : {x // x ∈ S}, (Finset.univ.filter (fun v : Fin N => cls v = ψ x.1)).card = s := by
    intro x
    rw [← hcls (ψ x.1), ← Set.ncard_coe_finset]
    congr 1; ext v; simp
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- At most `s^{|S| - |T|}` extensions of a fixed map on `T ⊆ S`. -/
lemma extToL_le {k : ℕ} {cls : Fin N → Fin k} {s : ℕ} (hcls : ClassesOfSize cls s)
    (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin k) (K : ℕ → Set (Finset (Fin m)))
    (top : ℕ) {S T : Finset (Fin m)} (hTS : T ⊆ S) (f₀ : {x // x ∈ T} → Fin N) :
    (ExtToL top (cls := cls) G ψ K hTS f₀).ncard ≤ s ^ (S.card - T.card) := by
  have hsd : S \ T ⊆ S := Finset.sdiff_subset
  calc (ExtToL top (cls := cls) G ψ K hTS f₀).ncard
      ≤ {f : {x // x ∈ S \ T} → Fin N | ∀ x, cls (f x) = ψ x.1}.ncard := by
        refine Set.ncard_le_ncard_of_injOn (resSub hsd) ?_ ?_ (Set.toFinite _)
        · rintro f ⟨⟨-, hc, -⟩, -⟩ x
          exact hc _
        · rintro f ⟨-, hf⟩ g ⟨-, hg⟩ hfg
          refine resSub_pair_injP hTS hsd (fun x hx => ?_) (hf.trans hg.symm) hfg
          by_cases hxT : x ∈ T
          · exact Or.inl hxT
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
    _ ≤ s ^ (S \ T).card := classMaps_le hcls ψ _
    _ = s ^ (S.card - T.card) := by rw [Finset.card_sdiff_of_subset hTS]

/-- Union bound over a finite index set. -/
private lemma ncard_le_sum_of_subset_biUnion {ι α : Type*} [Fintype α] (S : Set α) (I : Finset ι)
    (T : ι → Set α) (h : S ⊆ ⋃ i ∈ I, T i) : (S.ncard : ℝ) ≤ ∑ i ∈ I, ((T i).ncard : ℝ) := by
  classical
  have h1 : S.toFinset ⊆ I.biUnion (fun i => (T i).toFinset) := by
    intro a ha
    rw [Set.mem_toFinset] at ha
    obtain ⟨i, hi, hai⟩ := Set.mem_iUnion₂.mp (h ha)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Set.mem_toFinset.mpr hai⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  simp only [Set.ncard_eq_toFinset_card']
  exact_mod_cast h2

/-- One overlap pattern `p.1 a = p.2 b` allows at most `s^{|A|+|B|-1}` pairs. -/
private lemma overlap_piece_le {k : ℕ} {cls : Fin N → Fin k} {s : ℕ} (hcls : ClassesOfSize cls s)
    (ψ : Fin m → Fin k) {A B : Finset (Fin m)} {a b : Fin m} (ha : a ∈ A) (hb : b ∈ B) :
    {p : ({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N) |
        (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
        p.1 ⟨a, ha⟩ = p.2 ⟨b, hb⟩}.ncard ≤ s ^ (A.card + B.card - 1) := by
  have hBe : B.erase b ⊆ B := Finset.erase_subset b B
  calc _ ≤ ({f : {x // x ∈ A} → Fin N | ∀ x, cls (f x) = ψ x.1} ×ˢ
        {f : {x // x ∈ B.erase b} → Fin N | ∀ x, cls (f x) = ψ x.1}).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun p => (p.1, resSub hBe p.2)) ?_ ?_ (Set.toFinite _)
        · rintro p ⟨h1, h2, -⟩
          exact ⟨h1, fun x => h2 _⟩
        · rintro ⟨p1, p2⟩ ⟨-, -, hp⟩ ⟨q1, q2⟩ ⟨-, -, hq⟩ hpq
          simp only [Prod.mk.injEq] at hpq hp hq
          obtain ⟨h1, h2⟩ := hpq
          subst h1
          refine Prod.ext rfl (funext fun x => ?_)
          by_cases hx : x.1 = b
          · have hxb : x = ⟨b, hb⟩ := Subtype.ext hx
            rw [hxb]; exact hp.symm.trans hq
          · exact congrFun h2 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
    _ = _ := Set.ncard_prod
    _ ≤ s ^ A.card * s ^ (B.erase b).card :=
        Nat.mul_le_mul (classMaps_le hcls ψ A) (classMaps_le hcls ψ _)
    _ = s ^ (A.card + B.card - 1) := by
        rw [← pow_add, Finset.card_erase_of_mem hb]
        have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
        congr 1; omega

/-- At most `|A| |B| s^{|A|+|B|-1}` pairs of class-respecting maps on disjoint `A`, `B` have
intersecting images. -/
lemma overlap_pairs_le {k : ℕ} {cls : Fin N → Fin k} {s : ℕ} (hcls : ClassesOfSize cls s)
    (ψ : Fin m → Fin k) {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    ({p : ({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N) |
        (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
        ¬ Disjoint (Set.range p.1) (Set.range p.2)}.ncard : ℝ) ≤
      (A.card : ℝ) * B.card * (s : ℝ) ^ (A.card + B.card - 1) := by
  classical
  set T : Fin m × Fin m → Set (({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N)) :=
    fun ab => {p | (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
      ∃ (ha : ab.1 ∈ A) (hb : ab.2 ∈ B), p.1 ⟨ab.1, ha⟩ = p.2 ⟨ab.2, hb⟩} with hT
  have hsub : {p : ({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N) |
        (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
        ¬ Disjoint (Set.range p.1) (Set.range p.2)} ⊆ ⋃ ab ∈ A ×ˢ B, T ab := by
    rintro p ⟨h1, h2, h3⟩
    obtain ⟨y, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := Set.not_disjoint_iff.mp h3
    exact Set.mem_iUnion₂.mpr ⟨(a.1, b.1), Finset.mem_product.mpr ⟨a.2, b.2⟩,
      h1, h2, a.2, b.2, hb.symm⟩
  refine (ncard_le_sum_of_subset_biUnion _ _ T hsub).trans ?_
  calc ∑ ab ∈ A ×ˢ B, ((T ab).ncard : ℝ) ≤ ∑ _ab ∈ A ×ˢ B, (s : ℝ) ^ (A.card + B.card - 1) := by
        refine Finset.sum_le_sum fun ab hab => ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have hTe : T ab = {p : ({x // x ∈ A} → Fin N) × ({x // x ∈ B} → Fin N) |
            (∀ x, cls (p.1 x) = ψ x.1) ∧ (∀ x, cls (p.2 x) = ψ x.1) ∧
            p.1 ⟨ab.1, ha⟩ = p.2 ⟨ab.2, hb⟩} := by
          ext p; simp only [hT, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2, _, _, h⟩ => ⟨h1, h2, h⟩, fun ⟨h1, h2, h⟩ => ⟨h1, h2, ha, hb, h⟩⟩
        rw [hTe]
        exact_mod_cast overlap_piece_le hcls ψ ha hb
    _ = _ := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring

/-- Fibre-wise sum bound. -/
lemma ncard_le_sum_fiber {α β : Type*} [Fintype α] [Fintype β] (S : Set α) (ρ : α → β)
    (A : Finset β) (hS : ∀ a ∈ S, ρ a ∈ A) :
    (S.ncard : ℝ) ≤ ∑ b ∈ A, ({a | a ∈ S ∧ ρ a = b}.ncard : ℝ) := by
  refine ncard_le_sum_of_subset_biUnion S A _ fun a ha => ?_
  exact Set.mem_iUnion₂.mpr ⟨ρ a, hS a ha, ha, rfl⟩

/-- Fibre-wise constant upper bound. -/
lemma ncard_le_mul_of_fiber_le {α β : Type*} [Fintype α] [Fintype β] (S : Set α) (ρ : α → β)
    (A : Set β) (hS : ∀ a ∈ S, ρ a ∈ A) (K : ℝ)
    (hK : ∀ b ∈ A, ({a | a ∈ S ∧ ρ a = b}.ncard : ℝ) ≤ K) :
    (S.ncard : ℝ) ≤ K * A.ncard := by
  classical
  have h := ncard_le_sum_fiber S ρ A.toFinset (fun a ha => Set.mem_toFinset.mpr (hS a ha))
  refine h.trans ?_
  calc ∑ b ∈ A.toFinset, ({a | a ∈ S ∧ ρ a = b}.ncard : ℝ) ≤ ∑ _b ∈ A.toFinset, K :=
        Finset.sum_le_sum fun b hb => hK b (Set.mem_toFinset.mp hb)
    _ = K * A.ncard := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card', mul_comm]

end CubicSize
