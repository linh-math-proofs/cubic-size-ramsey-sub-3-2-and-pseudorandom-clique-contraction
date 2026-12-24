module

public import CaseCShell
public import CaseCPairs

@[expose] public section

/-! # CaseCDefs: fibres and useful pairs for the 3-shell argument of Case (c)

Section 3.2 of the source proof, Case (c), with `U' = U ∖ {h}`:

* `fiberN f₀ = N_h →_𝒴 J_h`: the maps `φ' ∈ Φ_𝒴(U')` with `φ'|_{V(𝒩_h)} = f₀`;
* `fiberStar g = N_h^* →_𝒴 J_h^*`: the maps `φ ∈ Φ_𝒴(V(J_h^*))` with `φ|_{V(𝒩_h^*)} = g`;
* `IsUseful f₀ g`: `f₀`, `g` have disjoint images and the glued copy of `𝒩_h ∪ 𝒩_h^*` has a
  typical number of level-`(r-1)` extensions to `ℱ` (error `ε`);
* `goodN ε`: the set `𝒰` of copies `N_h` of `𝒩_h` with at most `2 ε^{1/4} |𝒩_h^*|_G`
  non-useful partners (`ε^{1/4}` written `√√ε`).
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-- `N_h →_𝒴 J_h`: maps in `Φ_𝒴(U ∖ {h})` restricting to `f₀` on `V(𝒩_h)`. -/
def fiberN (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    Set ({x // x ∈ U.erase h} → Fin N) :=
  {φ | φ ∈ Phi cls G ψ H 𝒴 (U.erase h) ∧ resSub (nbrSet_subset_erase H U h) φ = f₀}

/-- `N_h^* →_𝒴 J_h^*`: maps in `Φ_𝒴(V(J_h^*))` restricting to `g` on `V(𝒩_h^*)`. -/
def fiberStar (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (g : {x // x ∈ layer H U h 3} → Fin N) :
    Set ({x // x ∈ U \ distBall H U h 2} → Fin N) :=
  {φ | φ ∈ Phi cls G ψ H 𝒴 (U \ distBall H U h 2) ∧
    resSub (layer_three_subset_star H U h) φ = g}

/-- The level-`(r-1)` extension target `s^{|ℱ| - |P|} ∏_{i=2}^{r-1} d_i^{e_i(ℱ) - e_i(P)}`
for `P = V(𝒩_h) ∪ V(𝒩_h^*)`. -/
noncomputable def pairTarget (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ)
    (U : Finset (Fin m)) (h : Fin m) : ℝ :=
  (s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) *
    ∏ i ∈ Finset.Icc 2 (r - 1),
      d i ^ (edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (pairSet H U h))

/-- `(N_h, N_h^*)` is useful: disjoint images and a typical number of level-`(r-1)`
extensions of the glued copy of `𝒩_h ∪ 𝒩_h^*` to `ℱ`. -/
def IsUseful (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ) (ε : ℝ) (U : Finset (Fin m))
    (h : Fin m) (f₀ : {x // x ∈ nbrSet H U h} → Fin N)
    (g : {x // x ∈ layer H U h 3} → Fin N) : Prop :=
  Disjoint (Set.range f₀) (Set.range g) ∧
    |((ExtToL (r - 1) (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
        (glueOn f₀ g)).ncard : ℝ) - pairTarget (r := r) H d s U h|
      ≤ ε * pairTarget (r := r) H d s U h

/-- Non-useful partners of `f₀` among the copies of `𝒩_h^*`. -/
def badPartners (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ) (ε : ℝ) (U : Finset (Fin m))
    (h : Fin m) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    Set ({x // x ∈ layer H U h 3} → Fin N) :=
  {g | g ∈ Copies r cls G ψ (bdry H) (layer H U h 3) ∧ ¬ IsUseful cls G ψ H d s ε U h f₀ g}

/-- `𝒰`: copies of `𝒩_h` with at most `2 ε^{1/4} |𝒩_h^*|_G` non-useful partners. -/
def goodN (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))) (ψ : Fin m → Fin r)
    (H : Finset (Finset (Fin m))) (d : ℕ → ℝ) (s : ℕ) (ε : ℝ) (U : Finset (Fin m))
    (h : Fin m) : Set ({x // x ∈ nbrSet H U h} → Fin N) :=
  {f₀ | f₀ ∈ Copies r cls G ψ (bdry H) (nbrSet H U h) ∧
    ((badPartners cls G ψ H d s ε U h f₀).ncard : ℝ) ≤
      2 * Real.sqrt (Real.sqrt ε) *
        ((Copies r cls G ψ (bdry H) (layer H U h 3)).ncard : ℝ)}

end CubicSize
