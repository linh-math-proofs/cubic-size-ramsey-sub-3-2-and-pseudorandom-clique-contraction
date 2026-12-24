module

public import Prelims
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-! # Ramsey: the multicolour graph Ramsey number `R_t(r)` exists

Ramsey's theorem for `t` colours and cliques `K_r`, in the form used in Section 5.2 of the source
proof (`q = R_t(r₀)`): there is `q ≥ r` such that every `t`-colouring of the pairs of any
`q`-set `Q` has a monochromatic `r`-subset.

The proof is the classical Erdős–Szekeres argument with an explicit bound:

* `exists_good_seq`: from any set `S` of at least `(t+1)^m` vertices of a linearly ordered type
  one extracts an `m`-set `T ⊆ S` in which the colour of a pair `{u, w}` with `u < w` depends only
  on its smaller endpoint `u` (repeatedly take the minimum and pigeonhole its neighbours);
* `ramsey_exists`: with `m = t(r-1)+1`, pigeonholing the "smaller-endpoint colours" of such a
  `T` yields `r` vertices sharing one colour, which span a monochromatic `K_r`.
-/

namespace CubicSize

open Finset

/-- **Ordered pre-monochromatic sequences.** If `|S| ≥ (t+1)^m`, then `S` contains an `m`-set `T`
such that for each `u ∈ T` all pairs `{u, w}` with `w ∈ T`, `u < w`, receive one common colour. -/
private lemma exists_good_seq {α : Type*} [LinearOrder α] (t : ℕ) (ht : 1 ≤ t)
    (col : Sym2 α → Fin t) :
    ∀ (m : ℕ) (S : Finset α), (t + 1) ^ m ≤ S.card →
      ∃ T ⊆ S, T.card = m ∧ ∀ u ∈ T, ∃ c : Fin t, ∀ w ∈ T, u < w → col s(u, w) = c := by
  intro m
  induction m with
  | zero => intro S _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    intro S hS
    have hP : 1 ≤ (t + 1) ^ m := Nat.one_le_pow _ _ (by omega)
    have hne : S.Nonempty := by
      rw [← card_pos]
      have : (t + 1) ^ m ≤ (t + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    set v := S.min' hne with hv
    have hvS : v ∈ S := S.min'_mem hne
    -- pigeonhole the colours of the pairs `{v, w}`, `w ∈ S \ {v}`
    have hcard : (univ : Finset (Fin t)).card * ((t + 1) ^ m - 1) < (S.erase v).card := by
      rw [card_univ, Fintype.card_fin, card_erase_of_mem hvS]
      obtain ⟨k, hk⟩ : ∃ k, (t + 1) ^ m = k + 1 := ⟨(t + 1) ^ m - 1, by omega⟩
      rw [pow_succ, hk] at hS
      rw [hk]
      have h1 : (k + 1) * (t + 1) = t * k + t + k + 1 := by ring
      have h2 : t * (k + 1 - 1) = t * k := by simp
      rw [h1] at hS; rw [h2]; omega
    obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S.erase v) (t := (univ : Finset (Fin t))) (f := fun w => col s(v, w))
      (fun _ _ => mem_univ _) hcard
    set C := (S.erase v).filter (fun w => col s(v, w) = c) with hC
    obtain ⟨T', hT'C, hT'card, hT'⟩ := ih C (by omega)
    have hCS : C ⊆ S.erase v := filter_subset _ _
    have hvT' : v ∉ T' := fun h => by simpa using hCS (hT'C h)
    refine ⟨insert v T', ?_, ?_, ?_⟩
    · exact insert_subset hvS ((hT'C.trans hCS).trans (erase_subset _ _))
    · rw [card_insert_of_notMem hvT', hT'card]
    · intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · refine ⟨c, fun w hw huw => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact absurd huw (lt_irrefl _)
        · exact (mem_filter.1 (hT'C hw)).2
      · obtain ⟨c', hc'⟩ := hT' u hu
        refine ⟨c', fun w hw huw => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · have : S.min' hne ≤ u := S.min'_le u (mem_erase.1 (hCS (hT'C hu))).2
          exact absurd huw (not_lt.2 this)
        · exact hc' w hw huw

/-- **Multicolour Ramsey theorem.** For `t ≥ 1` and `r`, there is `q ≥ r` such that for every
`q`-subset `Q` of `Fin N` and every colouring `col` of `Sym2 (Fin N)` with `t` colours, some
`r`-subset `M ⊆ Q` is monochromatic: all pairs of distinct vertices of `M` get one colour `c`. -/
theorem ramsey_exists (t r : ℕ) (ht : 1 ≤ t) :
    ∃ q : ℕ, r ≤ q ∧ ∀ (N : ℕ) (Q : Finset (Fin N)), Q.card = q →
      ∀ col : Sym2 (Fin N) → Fin t, ∃ c : Fin t, ∃ M ⊆ Q, M.card = r ∧
        ∀ u ∈ M, ∀ v ∈ M, u ≠ v → col s(u, v) = c := by
  classical
  refine ⟨max r ((t + 1) ^ (t * (r - 1) + 1)), le_max_left _ _, ?_⟩
  intro N Q hQ col
  obtain ⟨T, hTQ, hTcard, hT⟩ :=
    exists_good_seq t ht col (t * (r - 1) + 1) Q (by rw [hQ]; exact le_max_right _ _)
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  choose! g hg using hT
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T) (t := (univ : Finset (Fin t))) (f := g) (n := r - 1)
    (fun _ _ => mem_univ _) (by rw [card_univ, Fintype.card_fin, hTcard]; omega)
  obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq (s := T.filter (fun u => g u = c))
    (n := r) (by omega)
  refine ⟨c, M, fun x hx => hTQ (mem_filter.1 (hMsub hx)).1, hMcard, ?_⟩
  intro u hu v hv huv
  have hu' := mem_filter.1 (hMsub hu)
  have hv' := mem_filter.1 (hMsub hv)
  rcases lt_or_gt_of_ne huv with h | h
  · rw [hg u hu'.1 v hv'.1 h, hu'.2]
  · rw [Sym2.eq_swap, hg v hv'.1 u hu'.1 h, hv'.2]

end CubicSize
