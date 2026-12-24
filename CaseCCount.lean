module

public import CaseCPairs

@[expose] public section

/-! # CaseCCount: dense counting and dense extension on induced subcomplexes

Transport of the dense counting / dense extension conclusions (`DenseAt`, Kohayakawa–Rödl–
Skokan 2002 Thm 6.5, levels `≤ r - 1`) from complexes on `Fin ℓ` to induced subcomplexes
`K[S]` of a complex `K` on `Fin m`, mirroring `countsAt_induced` / `extendsAt_induced`
(relabelling along `finEmb S`).

* `isComplex_mono_top`: an `(r, top)`-complex is an `(r, top')`-complex for `top' ≤ top`;
* `denseCount_induced`: `|K[S]|^{(r-1)}_G = (1 ± β) s^{|S|} ∏_{i=2}^{r-1} d_i^{e_i(K[S])}`;
* `denseExt_induced`: all but `β |K[T]|^{(r-1)}_G` copies of `K[T]` (levels `≤ r-1`) have
  `(1 ± β) s^{|S|-|T|} ∏_{i=2}^{r-1} d_i^{e_i(K[S]) - e_i(K[T])}` extensions to `K[S]`.
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

lemma isComplex_mono_top {V : Type*} {k : ℕ} {cls : V → Fin k} {G : ℕ → Set (Finset V)}
    {top top' : ℕ} (h : top' ≤ top) (hG : IsComplex cls top G) : IsComplex cls top' G :=
  ⟨fun i hi hit => hG.1 i hi (hit.trans h), hG.2.1,
    fun i hi hit => hG.2.2 i hi (hit.trans h)⟩

/-- Dense counting on induced subcomplexes. -/
lemma denseCount_induced {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ}
    {s : ℕ} {β : ℝ} {L : ℕ} (hD : DenseAt cls G d s β L) {ψ : Fin m → Fin r}
    {K : ℕ → Set (Finset (Fin m))} (hK : IsComplex ψ r K) (S : Finset (Fin m))
    (hS : S.card ≤ L) :
    |((Copies (r - 1) cls G ψ K S).ncard : ℝ) -
        (s : ℝ) ^ S.card * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ edgesIn K i S|
      ≤ β * ((s : ℝ) ^ S.card * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ edgesIn K i S) := by
  have h := (hD S.card (ψ ∘ finEmb S) (relabel K S) hS
    (relabel_isComplex (isComplex_mono_top (Nat.sub_le r 1) hK) S)).1
  simp only [relabel_ncard] at h
  rw [copies_relabel]
  exact h

/-- Level-`top` extensions of `f₀` to `K[S]` correspond to extensions of its relabelling. -/
private lemma extToL_ncard {cls : Fin N → Fin r} (top : ℕ) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (K : ℕ → Set (Finset (Fin m))) {S T : Finset (Fin m)} (hTS : T ⊆ S)
    (f₀ : {x // x ∈ T} → Fin N) :
    (ExtToL top (cls := cls) G ψ K hTS f₀).ncard =
      (Extensions top cls G (ψ ∘ finEmb S) (relabel K S)
        (T.preimage (finEmb S) (finEmb S).injective.injOn)
        (pullEquiv (finEmb S) (preimage_range hTS) f₀)).ncard := by
  refine ncard_eq_of_equiv (pullEquiv (finEmb S) (finEmb_range S)) (fun f => ?_)
  simp only [ExtToL, Extensions, Set.mem_ofPred_eq]
  refine and_congr (mem_copies_pull cls G ψ top K (finEmb S) (finEmb_range S) f) ?_
  rw [funext_iff]
  simp only [resSub, pullEquiv_apply]
  constructor
  · intro h y
    exact h (subEquiv (finEmb S) (preimage_range hTS) y)
  · intro h x
    obtain ⟨y, rfl⟩ := (subEquiv (finEmb S) (preimage_range hTS)).surjective x
    exact h y

/-- Dense extension on induced subcomplexes. -/
lemma denseExt_induced {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ}
    {s : ℕ} {β : ℝ} {L : ℕ} (hD : DenseAt cls G d s β L) {ψ : Fin m → Fin r}
    {K : ℕ → Set (Finset (Fin m))} (hK : IsComplex ψ r K) {S T : Finset (Fin m)}
    (hTS : T ⊆ S) (hT : 1 ≤ T.card) (hTS' : T.card < S.card) (hS : S.card ≤ L) :
    ({f₀ | f₀ ∈ Copies (r - 1) cls G ψ K T ∧
        ¬ |((ExtToL (r - 1) (cls := cls) G ψ K hTS f₀).ncard : ℝ) -
            (s : ℝ) ^ (S.card - T.card) * ∏ i ∈ Finset.Icc 2 (r - 1),
              d i ^ (edgesIn K i S - edgesIn K i T)|
          ≤ β * ((s : ℝ) ^ (S.card - T.card) * ∏ i ∈ Finset.Icc 2 (r - 1),
              d i ^ (edgesIn K i S - edgesIn K i T))}.ncard : ℝ)
      ≤ β * ((Copies (r - 1) cls G ψ K T).ncard : ℝ) := by
  set B := T.preimage (finEmb S) (finEmb S).injective.injOn with hB
  have hBcard : B.card = T.card := by
    rw [← Finset.card_map (finEmb S), hB, map_preimage_eq (finEmb S) (finEmb_range S) hTS]
  have h := (hD S.card (ψ ∘ finEmb S) (relabel K S) hS
    (relabel_isComplex (isComplex_mono_top (Nat.sub_le r 1) hK) S)).2 B (by omega) (by omega)
  have hcop : (Copies (r - 1) cls G ψ K T).ncard =
      (Copies (r - 1) cls G (ψ ∘ finEmb S) (relabel K S) B).ncard :=
    ncard_eq_of_equiv (pullEquiv (finEmb S) (preimage_range hTS))
      (mem_copies_pull cls G ψ (r - 1) K (finEmb S) (preimage_range hTS))
  have hedge : ∀ i, (relabel K S i).ncard - edgesIn (relabel K S) i B =
      edgesIn K i S - edgesIn K i T := fun i => by
    rw [relabel_ncard]
    exact congrArg _ (edgesIn_pull K (finEmb S) (preimage_range hTS) i)
  simp only [hBcard, hedge] at h
  rw [hcop]
  refine le_of_eq_of_le ?_ h
  congr 1
  exact_mod_cast ncard_eq_of_equiv (pullEquiv (finEmb S) (preimage_range hTS)) (fun f₀ => by
    simp only [Set.mem_ofPred_eq]
    rw [extToL_ncard (r - 1) G ψ K hTS f₀]
    exact and_congr (mem_copies_pull cls G ψ (r - 1) K (finEmb S) (preimage_range hTS) f₀)
      Iff.rfl)

end CubicSize
