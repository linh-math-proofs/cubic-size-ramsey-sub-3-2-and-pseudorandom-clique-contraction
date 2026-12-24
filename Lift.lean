module

public import Prelims
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # Lift: the dense-block merging lift `H ↦ H^(16)` (Lemma 2.1, cubic case)

Lemma 2.1 of the source proof at `k = 2`, `Δ = 3`, cutoff scale `s = 6`, `θ = 11/6`, so
`r₀ = (s - 1)Δ + 1 = 16`, `θ^(r₀) = ((r₀ - k) + 1/θ)⁻¹ = 11/160` and
`n_{r₀} = ⌈(1 + (r₀ - k)Δ/k) n⌉ = 22 n`.

Cubic shortcut (Theorem 1.3(1) at `(k, Δ, s) = (2, 3, 6)`): every subgraph `J` of a graph of
maximum degree `≤ 3` with `v(J) ≥ 7` has `e(J) ≤ ⌊3 v(J)/2⌋`, hence `(e(J) - 1)/(v(J) - 2) ≤ 11/6`
(`lift_dense_small`). So a block union whose excess density exceeds `θ = 11/6` has at most `6`
vertices, without any connectivity argument.

Block structure: a *block list* is a partition of `E(H)` into blocks `E_j` with vertex sets
`V_j = ⋃ E_j`, satisfying (iii) `|E_j| - 1 ≥ θ(|V_j| - 2)` and (iv) `|V_j| ≤ 6`.  A block list
with the minimum number of blocks satisfies the failure of the merging inequality (2.1) on every
`I` with `|I| ≥ 2` (merging such an `I` would give a shorter block list).  Then a greedy proper
`16`-colouring of the block-intersection graph (maximum degree `≤ 5·3 = 15`) and padding every
block with `16 - |V_j|` fresh dummy vertices gives `H^(16)`.
-/

namespace CubicSize

open Finset

/-! ## Degree counting in a graph of maximum degree `≤ 3` -/

/-- A vertex of a graph of maximum degree `≤ 3` lies in at most `3` edges of any edge set. -/
private lemma incid_card_le {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, e ∈ H.edgeSet) (v : Fin n) :
    (F.filter (fun e => v ∈ e)).card ≤ 3 := by
  classical
  have h1 : F.filter (fun e => v ∈ e) ⊆ H.incidenceFinset v := by
    intro e he
    simp only [mem_filter] at he
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    exact ⟨hF e he.1, he.2⟩
  refine (card_le_card h1).trans ?_
  rw [SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have := hH v
  rw [Set.ncard_eq_toFinset_card'] at this
  convert this using 2
  ext; simp

/-- Handshake bound: an edge set `F` of a graph of maximum degree `≤ 3` whose edges lie inside
`U` has `2 |F| ≤ 3 |U|`. -/
private lemma two_card_le {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, e ∈ H.edgeSet)
    (U : Finset (Fin n)) (hU : ∀ e ∈ F, ∀ v ∈ e, v ∈ U) : 2 * F.card ≤ 3 * U.card := by
  classical
  have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := U) (t := F) (r := fun v e => v ∈ e)
  have hA : ∑ v ∈ U, (F.bipartiteAbove (fun v e => v ∈ e) v).card ≤ ∑ _v ∈ U, 3 :=
    sum_le_sum fun v _ => incid_card_le H hH F hF v
  have hB : ∑ _e ∈ F, 2 ≤ ∑ e ∈ F, (U.bipartiteBelow (fun v e => v ∈ e) e).card := by
    refine sum_le_sum fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by
        have := hF _ he; rw [SimpleGraph.mem_edgeSet] at this; exact this.ne
      have : ({a, b} : Finset (Fin n)) ⊆ U.bipartiteBelow (fun v e => v ∈ e) s(a, b) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [Finset.mem_bipartiteBelow]
        rcases hx with rfl | rfl
        · exact ⟨hU _ he _ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
        · exact ⟨hU _ he _ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
      simpa [card_pair hab] using card_le_card this
  simp only [sum_const, smul_eq_mul] at hA hB
  omega

/-- Cubic shortcut: an edge set `F` of a graph with maximum degree `≤ 3`, spanning `v ≥ 7`
vertices, satisfies `6 (|F| - 1) ≤ 11 (v - 2)`. -/
lemma lift_dense_small {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, e ∈ H.edgeSet)
    (U : Finset (Fin n)) (hU : ∀ e ∈ F, ∀ v ∈ e, v ∈ U) (hU7 : 7 ≤ U.card) :
    6 * ((F.card : ℝ) - 1) ≤ 11 * ((U.card : ℝ) - 2) := by
  have key := two_card_le H hH F hF U hU
  have : 6 * F.card + 16 ≤ 11 * U.card := by
    rcases Nat.lt_or_ge U.card 8 with h | h
    · have : U.card = 7 := by omega
      omega
    · omega
  have h' : (6 * F.card + 16 : ℝ) ≤ 11 * U.card := by exact_mod_cast this
  linarith

/-! ## Block lists and the minimal-merging argument -/

open Classical in
/-- The vertex set `V(B) = ⋃ B` of a block `B` of edges. -/
private noncomputable def bverts {n : ℕ} (B : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter (fun v => ∃ e ∈ B, v ∈ e)

private lemma mem_bverts {n : ℕ} {B : Finset (Sym2 (Fin n))} {v : Fin n} :
    v ∈ bverts B ↔ ∃ e ∈ B, v ∈ e := by
  classical
  unfold bverts; simp

/-- A block list: a partition of `E(H)` into nonempty blocks `B` satisfying (iii)
`6 (|B| - 1) ≥ 11 (|V(B)| - 2)` and (iv) `|V(B)| ≤ 6`. -/
private structure IsBlockList {n : ℕ} (H : SimpleGraph (Fin n))
    (L : Finset (Finset (Sym2 (Fin n)))) : Prop where
  disj : (L : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id
  cover : ∀ e, e ∈ L.biUnion id ↔ e ∈ H.edgeSet
  ne : ∀ B ∈ L, B.Nonempty
  dense : ∀ B ∈ L, 11 * (((bverts B).card : ℝ) - 2) ≤ 6 * ((B.card : ℝ) - 1)
  small : ∀ B ∈ L, (bverts B).card ≤ 6

/-- Failure of the merging inequality (2.1) on every `I ⊆ L` with `|I| ≥ 2`. -/
private def NoMerge {n : ℕ} (L : Finset (Finset (Sym2 (Fin n)))) : Prop :=
  ∀ I ⊆ L, 2 ≤ I.card → ((I.card : ℝ) - 1) ≤
    (11 / 6) * (((bverts (I.biUnion id)).card : ℝ) - 2 - ∑ B ∈ I, (((bverts B).card : ℝ) - 2))

private lemma bverts_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (bverts {s(a, b)}).card = 2 := by
  classical
  have : bverts {s(a, b)} = {a, b} := by
    ext v; simp [mem_bverts, eq_comm]
  rw [this, card_pair hab]

/-- The singleton block list. -/
private lemma singleton_blockList {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ L, IsBlockList H L := by
  classical
  refine ⟨H.edgeFinset.image (fun e => {e}), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨e, -, rfl⟩ := hx
    obtain ⟨f, -, rfl⟩ := hy
    show Disjoint ({e} : Finset (Sym2 (Fin n))) {f}
    rw [disjoint_singleton]
    rintro rfl; exact hxy rfl
  · intro e
    constructor
    · intro he
      obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hB
      rw [id, mem_singleton] at heB
      subst heB
      exact SimpleGraph.mem_edgeFinset.mp hf
    · intro he
      exact mem_biUnion.mpr ⟨{e}, mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr he),
        mem_singleton_self e⟩
  · intro B hB; simp only [mem_image] at hB; obtain ⟨e, -, rfl⟩ := hB; simp
  · intro B hB
    simp only [mem_image, SimpleGraph.mem_edgeFinset] at hB
    obtain ⟨e, he, rfl⟩ := hB
    induction e using Sym2.ind with
    | h a b =>
      rw [bverts_pair (H.mem_edgeSet.mp he).ne]; simp
  · intro B hB
    simp only [mem_image, SimpleGraph.mem_edgeFinset] at hB
    obtain ⟨e, he, rfl⟩ := hB
    induction e using Sym2.ind with
    | h a b => rw [bverts_pair (H.mem_edgeSet.mp he).ne]; omega

/-- Merging the blocks of an `I` violating (2.1)-failure gives a block list with fewer blocks. -/
private lemma merge {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    {L : Finset (Finset (Sym2 (Fin n)))} (hL : IsBlockList H L) {I : Finset (Finset (Sym2 (Fin n)))}
    (hI : I ⊆ L) (hI2 : 2 ≤ I.card)
    (h21 : (11 / 6) * (((bverts (I.biUnion id)).card : ℝ) - 2 -
      ∑ B ∈ I, (((bverts B).card : ℝ) - 2)) < (I.card : ℝ) - 1) :
    ∃ L', IsBlockList H L' ∧ L'.card < L.card := by
  classical
  set B₀ := I.biUnion id with hB₀
  refine ⟨insert B₀ (L \ I), ?_, ?_⟩
  swap
  · have h1 := card_insert_le B₀ (L \ I)
    have h2 := card_sdiff_of_subset hI
    have h3 := card_le_card hI
    omega
  have hdisjI : (I : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id :=
    hL.disj.subset (by exact_mod_cast hI)
  have hcard : B₀.card = ∑ B ∈ I, B.card := card_biUnion hdisjI
  -- (iii) for the merged block, strictly
  have hdense : 11 * (((bverts B₀).card : ℝ) - 2) < 6 * ((B₀.card : ℝ) - 1) := by
    have hs : ∑ B ∈ I, 11 * (((bverts B).card : ℝ) - 2) ≤ ∑ B ∈ I, 6 * ((B.card : ℝ) - 1) :=
      sum_le_sum fun B hB => hL.dense B (hI hB)
    rw [← mul_sum, ← mul_sum] at hs
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs h21
    have : (B₀.card : ℝ) = ∑ B ∈ I, (B.card : ℝ) := by rw [hcard]; push_cast; rfl
    rw [this]
    linarith
  have hedge : ∀ e ∈ B₀, e ∈ H.edgeSet := by
    intro e he
    exact (hL.cover e).mp (mem_biUnion.mpr (by
      obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he; exact ⟨B, hI hB, heB⟩))
  have hsmall : (bverts B₀).card ≤ 6 := by
    by_contra hc
    have := lift_dense_small H hH B₀ hedge (bverts B₀)
      (fun e he v hv => mem_bverts.mpr ⟨e, he, hv⟩) (by omega)
    linarith
  have hB₀ne : B₀.Nonempty := by
    obtain ⟨B, hB⟩ : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hL.ne B (hI hB)
    exact ⟨e, mem_biUnion.mpr ⟨B, hB, he⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_insert]
    refine (hL.disj.subset (by intro x hx; exact (mem_sdiff.mp hx).1)).insert ?_
    intro C hC hne
    simp only [mem_coe, mem_sdiff] at hC
    simp only [id, hB₀, disjoint_biUnion_left]
    intro B hB
    exact hL.disj (hI hB) hC.1 (fun h => hC.2 (h ▸ hB))
  · intro e
    rw [← hL.cover e]
    simp only [mem_biUnion, mem_insert, mem_sdiff, id, hB₀]
    constructor
    · rintro ⟨C, hC | hC, he⟩
      · subst hC; obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he; exact ⟨B, hI hB, heB⟩
      · exact ⟨C, hC.1, he⟩
    · rintro ⟨C, hC, he⟩
      by_cases hCI : C ∈ I
      · exact ⟨_, Or.inl rfl, mem_biUnion.mpr ⟨C, hCI, he⟩⟩
      · exact ⟨C, Or.inr ⟨hC, hCI⟩, he⟩
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hB₀ne
    · exact hL.ne C (mem_sdiff.mp hC).1
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hdense.le
    · exact hL.dense C (mem_sdiff.mp hC).1
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hsmall
    · exact hL.small C (mem_sdiff.mp hC).1

/-- A block list with the minimum number of blocks satisfies the failure of (2.1). -/
private lemma exists_blockList {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H) :
    ∃ L, IsBlockList H L ∧ NoMerge L := by
  classical
  have hex : ∃ k, ∃ L, IsBlockList H L ∧ L.card = k := by
    obtain ⟨L, hL⟩ := singleton_blockList H; exact ⟨_, L, hL, rfl⟩
  obtain ⟨L, hL, hLk⟩ := Nat.find_spec hex
  refine ⟨L, hL, fun I hI hI2 => ?_⟩
  by_contra hc
  obtain ⟨L', hL', hlt⟩ := merge H hH hL hI hI2 (lt_of_not_ge hc)
  exact Nat.find_min hex (hLk ▸ hlt) ⟨L', hL', rfl⟩

/-! ## Colouring the block-intersection graph -/

/-- Every vertex lies in at most `3` blocks (each block containing `v` contains an edge at `v`). -/
private lemma blocks_at_le {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    {L : Finset (Finset (Sym2 (Fin n)))} (hL : IsBlockList H L) (v : Fin n) :
    (L.filter (fun B => v ∈ bverts B)).card ≤ 3 := by
  classical
  have hch : ∀ B ∈ L.filter (fun B => v ∈ bverts B), ∃ e ∈ B, v ∈ e :=
    fun B hB => mem_bverts.mp (mem_filter.mp hB).2
  have : Nonempty (Sym2 (Fin n)) := ⟨s(v, v)⟩
  choose! g hg using hch
  calc _ ≤ ((L.biUnion id).filter (fun e => v ∈ e)).card := by
        refine card_le_card_of_injOn g (by
          intro B hB
          exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨B, (mem_filter.mp hB).1, (hg B hB).1⟩,
            (hg B hB).2⟩) ?_
        intro B hB B' hB' h
        rw [mem_coe] at hB hB'
        by_contra hne
        have := hL.disj (mem_filter.mp hB).1 (mem_filter.mp hB').1 hne
        exact disjoint_left.mp this (hg B hB).1 (h ▸ (hg B' hB').1)
    _ ≤ 3 := incid_card_le H hH _ (fun e he => (hL.cover e).mp he) v

/-- Greedy colouring: the block-intersection graph has maximum degree `≤ 3 · 5 = 15`, so there
is a colouring `χ₀ : V(H) → [16]` injective on every block vertex set. -/
private lemma exists_coloring {n : ℕ} (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H)
    {L : Finset (Finset (Sym2 (Fin n)))} (hL : IsBlockList H L) :
    ∃ χ : Fin n → Fin 16, ∀ B ∈ L, Set.InjOn χ (bverts B) := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∃ χ : Fin n → Fin 16, ∀ B ∈ L, ∀ u ∈ bverts B,
      ∀ w ∈ bverts B, u ∈ S → w ∈ S → χ u = χ w → u = w by
    obtain ⟨χ, hχ⟩ := h univ
    exact ⟨χ, fun B hB u hu w hw h => hχ B hB u hu w hw (mem_univ _) (mem_univ _) h⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S haS ih =>
    obtain ⟨χ, hχ⟩ := ih
    set C := ((L.filter (fun B => a ∈ bverts B)).biUnion (fun B => (bverts B).erase a)).image χ
      with hCdef
    have hC : C.card < 16 := by
      calc C.card ≤ _ := card_image_le
        _ ≤ ∑ B ∈ L.filter (fun B => a ∈ bverts B), ((bverts B).erase a).card := card_biUnion_le
        _ ≤ ∑ B ∈ L.filter (fun B => a ∈ bverts B), 5 := sum_le_sum fun B hB => by
              have := hL.small B (mem_filter.mp hB).1
              rw [card_erase_of_mem (mem_filter.mp hB).2]; omega
        _ ≤ 15 := by
              rw [sum_const, smul_eq_mul]; have := blocks_at_le H hH hL a; omega
        _ < 16 := by norm_num
    obtain ⟨c, hc⟩ : ∃ c, c ∉ C := by
      by_contra h; simp only [not_exists, not_not] at h
      have : (univ : Finset (Fin 16)) ⊆ C := fun c _ => h c
      have := card_le_card this; simp at this; omega
    have hmem : ∀ B ∈ L, ∀ u ∈ bverts B, ∀ w ∈ bverts B, u = a → w ≠ a → χ w ∈ C := by
      intro B hB u hu w hw hua hwa
      subst hua
      exact mem_image_of_mem χ (mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hu⟩,
        mem_erase.mpr ⟨hwa, hw⟩⟩)
    refine ⟨Function.update χ a c, fun B hB u hu w hw huS hwS h => ?_⟩
    rw [mem_insert] at huS hwS
    by_cases hua : u = a <;> by_cases hwa : w = a
    · rw [hua, hwa]
    · rw [hua, Function.update_self, Function.update_of_ne hwa] at h
      exact absurd (h ▸ hmem B hB u hu w hw hua hwa) hc
    · rw [hwa, Function.update_self, Function.update_of_ne hua] at h
      exact absurd (h.symm ▸ hmem B hB w hw u hu hwa hua) hc
    · rw [Function.update_of_ne hua, Function.update_of_ne hwa] at h
      exact hχ B hB u hu w hw (huS.resolve_left hua) (hwS.resolve_left hwa) h

/-! ## Transport along a relabelling of the vertex set -/

private lemma transport {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (H : SimpleGraph (Fin n))
    (E : Finset (Finset α)) (ι : Fin n → α) (ψ : α → Fin 16)
    (hι : Function.Injective ι) (hP : IsPartite ψ E) (hD : HDegLE 3 E)
    (hDen : DensLE 16 (11 / 160) E)
    (hS : ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : α → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W) (m : ℕ) (e : α ≃ Fin m) :
    ∃ (E' : Finset (Finset (Fin m))) (ι' : Fin n → Fin m) (ψ' : Fin m → Fin 16),
      Function.Injective ι' ∧ IsPartite ψ' E' ∧ HDegLE 3 E' ∧
      DensLE 16 (11 / 160) E' ∧
      ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : Fin m → Fin N), IsEmb E' M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι' u) ∈ W ∧ φ (ι' v) ∈ W := by
  classical
  refine ⟨E.image (fun x => x.map e.toEmbedding), e ∘ ι, ψ ∘ e.symm, e.injective.comp hι,
    ?_, ?_, ?_, ?_⟩
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    refine ⟨by rw [card_map]; exact (hP x hx).1, ?_⟩
    intro a ha b hb hab
    rw [mem_coe, mem_map_equiv] at ha hb
    have := (hP x hx).2 ha hb hab
    simpa using this
  · intro v
    rw [filter_image]
    refine card_image_le.trans ?_
    convert hD (e.symm v) using 2
    ext x; simp [mem_map_equiv]
  · intro F' hF' hF2
    set F := F'.image (fun x => x.map e.symm.toEmbedding) with hFdef
    have hinj : Function.Injective (fun x : Finset (Fin m) => x.map e.symm.toEmbedding) :=
      Finset.map_injective _
    have hFc : F.card = F'.card := card_image_of_injective _ hinj
    have hFE : F ⊆ E := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (hF' hx')
      simpa [Finset.map_map] using hy
    have hU : (F.biUnion id).card = (F'.biUnion id).card := by
      have : F.biUnion id = (F'.biUnion id).map e.symm.toEmbedding := by
        ext a; simp [hFdef, mem_map_equiv]
      rw [this, card_map]
    have := hDen F hFE (hFc ▸ hF2)
    rw [hFc, hU] at this
    exact this
  · intro N M φ hφ u v huv
    have hφ' : IsEmb E M (φ ∘ e) := by
      refine ⟨hφ.1.comp e.injective, fun x hx => ?_⟩
      have := hφ.2 _ (mem_image_of_mem _ hx)
      rwa [map_eq_image, image_image] at this
    exact hS N M (φ ∘ e) hφ' u v huv

/-! ## The padded blocks -/

/-- Dummy colours of block `B`: the colours not used by `χ₀` on `V(B)`. -/
private abbrev Dum {n : ℕ} (L : Finset (Finset (Sym2 (Fin n)))) (χ : Fin n → Fin 16) (B : L) :
    Type := {c : Fin 16 // c ∉ (bverts B.1).image χ}

/-- Vertex type of `H^(16)`: the vertices of `H` plus one dummy per (block, unused colour). -/
private abbrev LV {n : ℕ} (L : Finset (Finset (Sym2 (Fin n)))) (χ : Fin n → Fin 16) : Type :=
  Fin n ⊕ (Σ B : L, Dum L χ B)

/-- The dummy embedding of block `B`. -/
private def dumEmb {n : ℕ} (L : Finset (Finset (Sym2 (Fin n)))) (χ : Fin n → Fin 16) (B : L) :
    Dum L χ B ↪ LV L χ :=
  ⟨fun c => Sum.inr ⟨B, c⟩, fun c c' h => by simpa using h⟩

private lemma dumEmb_apply {n : ℕ} {L : Finset (Finset (Sym2 (Fin n)))} {χ : Fin n → Fin 16}
    {B : L} (c : Dum L χ B) : dumEmb L χ B c = Sum.inr ⟨B, c⟩ := rfl

/-- The padded edge `f_B = V(B) ⊔ D_B` of `H^(16)`. -/
private noncomputable def fB {n : ℕ} (L : Finset (Finset (Sym2 (Fin n)))) (χ : Fin n → Fin 16) (B : L) :
    Finset (LV L χ) :=
  (bverts B.1).map Function.Embedding.inl ∪ (univ : Finset (Dum L χ B)).map (dumEmb L χ B)

private lemma inl_mem_fB {n : ℕ} {L : Finset (Finset (Sym2 (Fin n)))} {χ : Fin n → Fin 16}
    {B : L} {v : Fin n} : (Sum.inl v : LV L χ) ∈ fB L χ B ↔ v ∈ bverts B.1 := by
  simp [fB, dumEmb]

private lemma inr_mem_fB {n : ℕ} {L : Finset (Finset (Sym2 (Fin n)))} {χ : Fin n → Fin 16}
    {B : L} {x : Σ B : L, Dum L χ B} : (Sum.inr x : LV L χ) ∈ fB L χ B ↔ x.1 = B := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨v, -, hv⟩ := mem_map.mp h
      simp at hv
    · obtain ⟨c, -, hc⟩ := mem_map.mp h
      rw [dumEmb_apply] at hc
      rw [← Sum.inr.inj hc]
  · intro h
    obtain ⟨B', c⟩ := x
    simp only at h
    subst h
    exact mem_union_right _ (mem_map.mpr ⟨c, mem_univ _, rfl⟩)

private lemma card_dum {n : ℕ} {L : Finset (Finset (Sym2 (Fin n)))} {χ : Fin n → Fin 16} (B : L)
    (hχ : Set.InjOn χ (bverts B.1)) : Fintype.card (Dum L χ B) + (bverts B.1).card = 16 := by
  have h16 := card_le_univ ((bverts B.1).image χ)
  rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injOn hχ]
  rw [card_image_of_injOn hχ, Fintype.card_fin] at h16
  simp only [Fintype.card_fin]
  omega

/-! ## Lemma 2.1: the lift -/

private lemma two_le_bverts {n : ℕ} {H : SimpleGraph (Fin n)} {L : Finset (Finset (Sym2 (Fin n)))}
    (hL : IsBlockList H L) {B : Finset (Sym2 (Fin n))} (hB : B ∈ L) : 2 ≤ (bverts B).card := by
  classical
  obtain ⟨e, he⟩ := hL.ne B hB
  have hE : e ∈ H.edgeSet := (hL.cover e).mp (mem_biUnion.mpr ⟨B, hB, he⟩)
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := (H.mem_edgeSet.mp hE).ne
    have : ({a, b} : Finset (Fin n)) ⊆ bverts B := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_bverts.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩
      · exact mem_bverts.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩
    simpa [card_pair hab] using card_le_card this

private lemma fB_injective {n : ℕ} {H : SimpleGraph (Fin n)} {L : Finset (Finset (Sym2 (Fin n)))}
    (hL : IsBlockList H L) {χ : Fin n → Fin 16} (hχ : ∀ B ∈ L, Set.InjOn χ (bverts B)) :
    Function.Injective (fB L χ) := by
  intro B B' h
  have hc := card_dum B (hχ B.1 B.2)
  have h6 := hL.small B.1 B.2
  obtain ⟨c⟩ : Nonempty (Dum L χ B) := Fintype.card_pos_iff.mp (by omega)
  have : (Sum.inr ⟨B, c⟩ : LV L χ) ∈ fB L χ B' := h ▸ inr_mem_fB.mpr rfl
  exact inr_mem_fB.mp this

/-- Lemma 2.1 on an abstract finite vertex type `α = V(H) ⊔ dummies`. -/
private lemma lift_gen (n : ℕ) (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (E : Finset (Finset α)) (ι : Fin n → α)
      (ψ : α → Fin 16),
      Fintype.card α ≤ 22 * n ∧ Function.Injective ι ∧ IsPartite ψ E ∧ HDegLE 3 E ∧
      DensLE 16 (11 / 160) E ∧
      ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : α → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W := by
  classical
  obtain ⟨L, hL, hNM⟩ := exists_blockList H hH
  obtain ⟨χ, hχ⟩ := exists_coloring H hH hL
  have hinj := fB_injective hL hχ
  have hcd : ∀ B : L, Fintype.card (Dum L χ B) + (bverts B.1).card = 16 :=
    fun B => card_dum B (hχ B.1 B.2)
  refine ⟨LV L χ, inferInstance, inferInstance, univ.image (fB L χ), Sum.inl,
    Sum.elim χ (fun x => x.2.1), ?_, Sum.inl_injective, ?_, ?_, ?_, ?_⟩
  · -- vertex count `m ≤ n + 14 |L| ≤ n + 14 e(H) ≤ 22 n`
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have h1 : ∑ B : L, Fintype.card (Dum L χ B) ≤ ∑ _B : L, 14 := sum_le_sum fun B _ => by
      have := hcd B; have := two_le_bverts hL B.2; omega
    rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h1
    have h2 : L.card ≤ (L.biUnion id).card := by
      rw [card_biUnion hL.disj]
      calc L.card = ∑ _B ∈ L, 1 := by simp
        _ ≤ _ := sum_le_sum fun B hB => card_pos.mpr (hL.ne B hB)
    have h3 := two_card_le H hH (L.biUnion id) (fun e he => (hL.cover e).mp he) univ
      (fun _ _ _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at h3
    omega
  · -- `16`-partite
    intro x hx
    obtain ⟨B, -, rfl⟩ := mem_image.mp hx
    refine ⟨?_, ?_⟩
    · rw [fB, card_union_of_disjoint, card_map, card_map, card_univ]
      · have := hcd B; omega
      · rw [disjoint_left]
        intro a ha hb
        obtain ⟨v, -, rfl⟩ := mem_map.mp ha
        obtain ⟨c, -, hc⟩ := mem_map.mp hb
        rw [dumEmb_apply] at hc
        simp at hc
    · intro a ha b hb hab
      rw [mem_coe] at ha hb
      rcases a with a | ⟨B1, c1⟩ <;> rcases b with b | ⟨B2, c2⟩
      · simp only [Sum.elim_inl] at hab
        rw [hχ B.1 B.2 (inl_mem_fB.mp ha) (inl_mem_fB.mp hb) hab]
      · have h2 : B2 = B := inr_mem_fB.mp hb
        subst h2
        exact absurd (mem_image.mpr ⟨a, inl_mem_fB.mp ha, hab⟩) c2.2
      · have h1 : B1 = B := inr_mem_fB.mp ha
        subst h1
        exact absurd (mem_image.mpr ⟨b, inl_mem_fB.mp hb, hab.symm⟩) c1.2
      · have h1 : B1 = B := inr_mem_fB.mp ha
        have h2 : B2 = B := inr_mem_fB.mp hb
        subst h1 h2
        simp only [Sum.elim_inr] at hab
        rw [Subtype.ext hab]
  · -- maximum degree `≤ 3`
    intro x
    rw [filter_image]
    refine card_image_le.trans ?_
    rcases x with v | ⟨B, c⟩
    · calc _ ≤ (L.filter (fun B => v ∈ bverts B)).card := by
            refine card_le_card_of_injOn Subtype.val (by
              intro B hB
              exact mem_filter.mpr ⟨B.2, inl_mem_fB.mp (mem_filter.mp hB).2⟩)
              Subtype.val_injective.injOn
        _ ≤ 3 := blocks_at_le H hH hL v
    · calc _ ≤ ({B} : Finset L).card := card_le_card (by
            intro B' hB'
            exact mem_singleton.mpr (inr_mem_fB.mp (mem_filter.mp hB').2).symm)
        _ ≤ 3 := by simp
  · -- density: for `F ⊆ E` indexed by blocks `I`, `|⋃ F| = |U_I| + Σ_{j ∈ I} (16 - |V_j|)`,
    -- and the failure of (2.1) on `I` gives `|I| - 1 ≤ (11/160) (|⋃ F| - 16)`
    intro F hF hF2
    set I' : Finset L := univ.filter (fun B => fB L χ B ∈ F) with hI'
    have hFI : F = I'.image (fB L χ) := by
      ext x; constructor
      · intro hx
        obtain ⟨B, -, rfl⟩ := mem_image.mp (hF hx)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
      · intro hx; obtain ⟨B, hB, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hB).2
    have hFc : F.card = I'.card := by rw [hFI, card_image_of_injective _ hinj]
    set I : Finset (Finset (Sym2 (Fin n))) := I'.map (Function.Embedding.subtype _) with hI
    have hIL : I ⊆ L := by intro B hB; obtain ⟨B', -, rfl⟩ := mem_map.mp hB; exact B'.2
    have hIc : I.card = I'.card := card_map _
    have hnm := hNM I hIL (by omega)
    have hsplit : F.biUnion id = (bverts (I.biUnion id)).map Function.Embedding.inl ∪
        I'.biUnion (fun B => (univ : Finset (Dum L χ B)).map (dumEmb L χ B)) := by
      ext x
      rcases x with v | ⟨B, c⟩
      · constructor
        · intro h
          obtain ⟨x, hx, hvx⟩ := mem_biUnion.mp h
          rw [hFI] at hx
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
          obtain ⟨e, he, hve⟩ := mem_bverts.mp (inl_mem_fB.mp hvx)
          exact mem_union_left _ (mem_map_of_mem _ (mem_bverts.mpr
            ⟨e, mem_biUnion.mpr ⟨B.1, mem_map_of_mem _ hB, he⟩, hve⟩))
        · intro h
          rcases mem_union.mp h with h | h
          · obtain ⟨w, hw, hwv⟩ := mem_map.mp h
            simp only [Function.Embedding.inl_apply, Sum.inl.injEq] at hwv
            subst hwv
            obtain ⟨e, he, hve⟩ := mem_bverts.mp hw
            obtain ⟨B, hB, heB⟩ := mem_biUnion.mp he
            obtain ⟨B', hB', rfl⟩ := mem_map.mp hB
            exact mem_biUnion.mpr ⟨fB L χ B', by rw [hFI]; exact mem_image_of_mem _ hB',
              inl_mem_fB.mpr (mem_bverts.mpr ⟨e, heB, hve⟩)⟩
          · obtain ⟨B, -, hB⟩ := mem_biUnion.mp h
            obtain ⟨c, -, hc⟩ := mem_map.mp hB
            rw [dumEmb_apply] at hc
            simp at hc
      · have hR : (Sum.inr ⟨B, c⟩ : LV L χ) ∈ (univ : Finset (Dum L χ B)).map (dumEmb L χ B) :=
          mem_map.mpr ⟨c, mem_univ _, rfl⟩
        constructor
        · intro h
          obtain ⟨x, hx, hvx⟩ := mem_biUnion.mp h
          rw [hFI] at hx
          obtain ⟨B', hB', rfl⟩ := mem_image.mp hx
          have : B = B' := inr_mem_fB.mp hvx
          subst this
          exact mem_union_right _ (mem_biUnion.mpr ⟨B, hB', hR⟩)
        · intro h
          rcases mem_union.mp h with h | h
          · obtain ⟨w, -, hw⟩ := mem_map.mp h; simp at hw
          · obtain ⟨B', hB', h'⟩ := mem_biUnion.mp h
            obtain ⟨c', -, hc'⟩ := mem_map.mp h'
            rw [dumEmb_apply] at hc'
            have hBB : B' = B := congrArg Sigma.fst (Sum.inr.inj hc')
            subst hBB
            exact mem_biUnion.mpr ⟨fB L χ B', by rw [hFI]; exact mem_image_of_mem _ hB',
              inr_mem_fB.mpr rfl⟩
    have hU : ((F.biUnion id).card : ℝ) =
        (bverts (I.biUnion id)).card + ∑ B ∈ I', (Fintype.card (Dum L χ B) : ℝ) := by
      rw [hsplit, card_union_of_disjoint, card_map, card_biUnion]
      · simp only [card_map, card_univ]; push_cast; rfl
      · intro B1 _ B2 _ hne
        try simp only [Function.onFun]
        rw [disjoint_left]
        intro a ha hb
        obtain ⟨c1, -, rfl⟩ := mem_map.mp ha
        obtain ⟨c2, -, h⟩ := mem_map.mp hb
        rw [dumEmb_apply, dumEmb_apply] at h
        exact hne (congrArg Sigma.fst (Sum.inr.inj h)).symm
      · rw [disjoint_left]
        intro a ha hb
        obtain ⟨v, -, rfl⟩ := mem_map.mp ha
        obtain ⟨B, -, hB⟩ := mem_biUnion.mp hb
        obtain ⟨c, -, hc⟩ := mem_map.mp hB
        rw [dumEmb_apply] at hc
        simp at hc
    have hD : ∑ B ∈ I', (Fintype.card (Dum L χ B) : ℝ) =
        ∑ B ∈ I', (16 - ((bverts B.1).card : ℝ)) := by
      refine sum_congr rfl fun B _ => ?_
      have : ((Fintype.card (Dum L χ B) : ℕ) : ℝ) + ((bverts B.1).card : ℝ) = 16 := by
        exact_mod_cast hcd B
      linarith
    rw [hU, hD, hFc]
    rw [hIc, hI, sum_map] at hnm
    simp only [Function.Embedding.coe_subtype, sum_sub_distrib, sum_const, nsmul_eq_mul]
      at hnm ⊢
    linarith
  · -- shadow property
    intro N M φ hφ u v huv
    obtain ⟨B, hB, he⟩ := mem_biUnion.mp ((hL.cover s(u, v)).mpr huv)
    refine ⟨(fB L χ ⟨B, hB⟩).image φ, hφ.2 _ (mem_image_of_mem _ (mem_univ _)),
      mem_image_of_mem _ (inl_mem_fB.mpr (mem_bverts.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩)),
      mem_image_of_mem _ (inl_mem_fB.mpr (mem_bverts.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩))⟩

/-- **Lemma 2.1** (cubic case, `r₀ = 16`, `θ^(r₀) = 11/160`).  Every graph `H` on `Fin n` with
maximum degree `≤ 3` lifts to a `16`-partite `16`-graph `E = H^(16)` on `Fin m ⊇ ι(Fin n)` with
`m ≤ 22 n`, maximum degree `≤ 3`, `16`-density `≤ 11/160`, and the `2`-shadow projection
property: every injective homomorphism of `E` into a `16`-graph `M` restricts (via `ι`) to an
injective map sending every edge of `H` into some edge of `M`. -/
theorem lift (n : ℕ) (H : SimpleGraph (Fin n)) (hH : MaxDegLE 3 H) :
    ∃ (m : ℕ) (E : Finset (Finset (Fin m))) (ι : Fin n → Fin m) (ψ : Fin m → Fin 16),
      m ≤ 22 * n ∧ Function.Injective ι ∧ IsPartite ψ E ∧ HDegLE 3 E ∧
      DensLE 16 (11 / 160) E ∧
      ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : Fin m → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W := by
  obtain ⟨α, _, _, E, ι, ψ, hcard, hι, hP, hD, hDen, hS⟩ := lift_gen n H hH
  obtain ⟨E', ι', ψ', h1, h2, h3, h4, h5⟩ :=
    transport H E ι ψ hι hP hD hDen hS _ (Fintype.equivFin α)
  exact ⟨_, E', ι', ψ', hcard, h1, h2, h3, h4, h5⟩

end CubicSize
