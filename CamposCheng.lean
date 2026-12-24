module

public import Prelims
public import HCCover

@[expose] public section

/-! # CamposCheng: the cover hypergraph container lemma (finite `Finset` form)

M. Campos, X. Cheng, *Containers meets Park–Pham*, arXiv:2612.07914, Theorem 1.1 (the cover
container lemma with logarithmic dependence on the uniformity), restated for a hypergraph `𝓗`
given as a `Finset` of edges on the full vertex set of a finite type `α`.

For an `r`-bounded `𝓗` (`2 ≤ r`, `2 ≤ |α|`) and `0 < q < δ < 1/2` there are a fingerprint family
`𝒮` and a container map `g` such that every independent set `I` (no edge of `𝓗` inside `I`) has
a fingerprint `S ∈ 𝒮` with `S ⊆ I ⊆ g S`, every fingerprint has at most
`2^14 q log|α| log r |α| / δ` elements, and every container `C = g S` carries a family `𝓕` of
nonempty subsets of `C` covering every edge of `𝓗` inside `C` with `q`-weight
`∑_{Y ∈ 𝓕} q^{|Y|} ≤ δ q |C|`.

Proof: port inline the formalization `Hypergraph.exists_containers_cover` of the
`HypergraphContainers` library (G. Dahia, Lean v4.36, Mathlib only), and transfer from
`Hypergraph α` / `Set α` to `Finset`.
-/

namespace CubicSize

open Finset Hypergraph

/-- The coordinate set of a set of vertices, as a `Finset`. -/
private noncomputable def finOf {α : Type*} [Fintype α] (s : Set α) : Finset α :=
  by classical exact Finset.univ.filter (· ∈ s)

private lemma coe_finOf {α : Type*} [Fintype α] (s : Set α) : (finOf s : Set α) = s := by
  classical
  ext x
  simp [finOf]

/-- **Campos–Cheng cover container lemma** (arXiv:2612.07914, Theorem 1.1). -/
theorem camposCheng {α : Type*} [DecidableEq α] [Fintype α] (𝓗 : Finset (Finset α)) (r : ℕ)
    (hr : 2 ≤ r) (hb : ∀ e ∈ 𝓗, e.card ≤ r) (hV : 2 ≤ Fintype.card α) (q δ : ℝ) (hq : 0 < q)
    (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Finset (Finset α)) (g : Finset α → Finset α),
      (∀ I : Finset α, (∀ e ∈ 𝓗, ¬ e ⊆ I) → ∃ S ∈ 𝒮, S ⊆ I ∧ I ⊆ g S) ∧
      ∀ S ∈ 𝒮, (S.card : ℝ) ≤
          2 ^ 14 * q * Real.log (Fintype.card α) * Real.log r * (Fintype.card α) / δ ∧
        ∃ 𝓕 : Finset (Finset α), (∀ Y ∈ 𝓕, Y.Nonempty ∧ Y ⊆ g S) ∧
          (∀ e ∈ 𝓗, e ⊆ g S → ∃ Y ∈ 𝓕, Y ⊆ e) ∧
          ∑ Y ∈ 𝓕, q ^ Y.card ≤ δ * q * (g S).card := by
  classical
  -- The hypergraph on the full vertex set `α` with edge set `𝓗`.
  let H : Hypergraph α := ⟨Set.univ, (fun e : Finset α ↦ (e : Set α)) '' (𝓗 : Set (Finset α)),
    fun _ _ ↦ Set.subset_univ _⟩
  have hVH : V(H).ncard = Fintype.card α := by
    simp [H, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hbd : H.IsBounded r := by
    rintro _ ⟨e, he, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hb e he
  obtain ⟨F, hF⟩ := exists_containers_cover (H := H) (by rw [hVH]; exact hV) hr hbd hq hqδ hδ
  refine ⟨Finset.univ.filter (fun S : Finset α ↦ (S : Set α) ∈ F.fingerprints),
    fun S ↦ finOf (F.container S), ?_, ?_⟩
  · intro I hI
    have hInd : H.IsIndep (I : Set α) := by
      refine ⟨Set.subset_univ _, ?_⟩
      rintro _ ⟨e, he, rfl⟩ hsub
      exact hI e he (Finset.coe_subset.1 hsub)
    refine ⟨finOf (F.fingerprint I), ?_, ?_, ?_⟩
    · simpa [coe_finOf] using F.fingerprint_mem _ hInd
    · rw [← Finset.coe_subset, coe_finOf]
      exact F.fingerprint_subset _ hInd
    · rw [← Finset.coe_subset, coe_finOf, coe_finOf]
      exact F.subset_container _ hInd
  · intro S hS
    have hS' : (S : Set α) ∈ F.fingerprints := (Finset.mem_filter.1 hS).2
    obtain ⟨hcard, G, hGV, hGne, hGcov, hGw⟩ := hF _ hS'
    have hgS : (finOf (F.container S) : Set α) = F.container S := coe_finOf _
    refine ⟨?_, Finset.univ.filter (fun Y : Finset α ↦ (Y : Set α) ∈ E(G)), ?_, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, ← hVH]
      exact hcard
    · intro Y hY
      have hYE : (Y : Set α) ∈ E(G) := (Finset.mem_filter.1 hY).2
      refine ⟨Finset.coe_nonempty.1 (hGne _ hYE), ?_⟩
      rw [← Finset.coe_subset, hgS, ← hGV]
      exact G.subset_vertexSet_of_mem_edgeSet' hYE
    · intro e he heS
      have hmem : (e : Set α) ∈ E(H.induce (F.container S)) := by
        refine ⟨⟨e, he, rfl⟩, ?_⟩
        rw [← hgS]
        exact Finset.coe_subset.2 heS
      obtain ⟨f, hf, hfe⟩ := hGcov _ hmem
      refine ⟨finOf f, ?_, ?_⟩
      · simpa [coe_finOf] using hf
      · rw [← Finset.coe_subset, coe_finOf]
        exact hfe
    · have hE : E(G) = (fun Y : Finset α ↦ (Y : Set α)) ''
          ((Finset.univ.filter (fun Y : Finset α ↦ (Y : Set α) ∈ E(G)) : Finset (Finset α)) :
            Set (Finset α)) := by
        ext f
        constructor
        · intro hf
          exact ⟨finOf f, by simpa [coe_finOf] using hf, coe_finOf f⟩
        · rintro ⟨Y, hY, rfl⟩
          exact (Finset.mem_filter.1 hY).2
      have hw : G.weight q = ∑ Y ∈ Finset.univ.filter (fun Y : Finset α ↦ (Y : Set α) ∈ E(G)),
          q ^ Y.card := by
        rw [Hypergraph.weight]
        conv_lhs => rw [hE]
        rw [finsum_mem_image Finset.coe_injective.injOn, finsum_mem_coe_finset]
        simp_rw [Set.ncard_coe_finset]
      rw [← hw, ← Set.ncard_coe_finset, hgS]
      exact hGw

end CubicSize
