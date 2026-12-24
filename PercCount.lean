module

public import BinomialWeight

@[expose] public section

/-! # PercCount: generic counting and union-bound lemmas for the percolation host (Section 5.2)

* `card_superset_le` — at most `C(|V| - |W|, q - |W|)` `q`-subsets of a finite type contain `W`.
* `sum_biUnion_le_of_nonneg` — the union bound for a nonnegative weight over a covered family.
* `sum_powerset_card_le` — a sum over `A ⊆ S` with `|A| ≤ L` of a function of `|A|` regroups by
  size as `Σ_{ℓ ≤ L} C(|S|, ℓ) g(ℓ)`.
-/

namespace CubicSize

open Finset

/-- At most `C(|V| - |W|, q - |W|)` of the `q`-subsets of a finite type `V` contain a fixed `W`. -/
lemma card_superset_le {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) (q : ℕ) :
    (((univ : Finset V).powersetCard q).filter (fun Q => W ⊆ Q)).card ≤
      (Fintype.card V - W.card).choose (q - W.card) := by
  have h := card_le_card_of_injOn (fun Q => Q \ W)
    (t := (univ \ W).powersetCard (q - W.card))
    (s := ((univ : Finset V).powersetCard q).filter (fun Q => W ⊆ Q)) ?_ ?_
  · rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ] at h
    exact h
  · intro Q hQ
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hQ
    rw [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hQ.2, hQ.1]
  · intro Q₁ hQ₁ Q₂ hQ₂ h
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hQ₁ hQ₂
    have e1 := sdiff_union_of_subset hQ₁.2
    have e2 := sdiff_union_of_subset hQ₂.2
    simp only at h
    rw [← e1, ← e2, h]

/-- **Union bound.**  If `s ⊆ ⋃_{i ∈ I} T i` and `f ≥ 0`, then `Σ_s f ≤ Σ_{i ∈ I} Σ_{T i} f`. -/
lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] (s : Finset β) (I : Finset ι)
    (T : ι → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) (hs : s ⊆ I.biUnion T) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ I, ∑ x ∈ T i, f x := by
  classical
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ I.biUnion T, f x :=
        sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hf x
    _ ≤ ∑ i ∈ I, ∑ x ∈ T i, f x := by
        clear hs
        induction I using Finset.induction_on with
        | empty => simp
        | insert a I ha ih =>
          rw [biUnion_insert, sum_insert ha]
          have h1 := sum_union_inter (s₁ := T a) (s₂ := I.biUnion T) (f := f)
          have h2 : 0 ≤ ∑ x ∈ T a ∩ I.biUnion T, f x := sum_nonneg fun x _ => hf x
          linarith

/-- Regrouping a sum over `{A ⊆ S : |A| ≤ L}` of a function of `|A|` by the size `ℓ = |A|`. -/
lemma sum_powerset_card_le {β : Type*} [DecidableEq β] (S : Finset β) (L : ℕ) (g : ℕ → ℝ) :
    ∑ A ∈ S.powerset.filter (fun A => A.card ≤ L), g A.card =
      ∑ ℓ ∈ range (L + 1), (S.card.choose ℓ : ℝ) * g ℓ := by
  rw [← sum_fiberwise_of_maps_to (g := fun A : Finset β => A.card) (t := range (L + 1))
    (fun A hA => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hA).2))]
  refine sum_congr rfl fun ℓ hℓ => ?_
  have hset : (S.powerset.filter (fun A => A.card ≤ L)).filter (fun A => A.card = ℓ) =
      S.powersetCard ℓ := by
    rw [powersetCard_eq_filter, filter_filter]
    refine filter_congr fun A _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hℓ), h⟩
  rw [sum_congr hset (fun A hA => by rw [(mem_powersetCard.1 hA).2]), sum_const,
    card_powersetCard, nsmul_eq_mul]

end CubicSize
