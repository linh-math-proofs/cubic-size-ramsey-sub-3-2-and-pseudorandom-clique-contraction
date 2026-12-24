module

public import Spec
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Prelims: uniform hypergraphs, embeddings, densities and `𝒴`-avoidance

Shared vocabulary for the whole formalization (all on finite vertex types `Fin m`, `Fin N`).

* An `r`-graph is a `Finset (Finset α)` all of whose edges have `r` elements (`IsUnif`).
* `IsEmb H X φ`: `φ` is an injective homomorphism of the edge set `H` into `X`.
* `HDegLE Δ H`: every vertex lies in at most `Δ` edges of `H`.
* `DensLE r θ H`: the `r`-density `m_(r)(H) = max (e(J) - 1)/(v(J) - r)` over subgraphs `J` with
  `e(J) ≥ 2` is at most `θ`; a subgraph is encoded by its edge set `F ⊆ H`, whose vertex set is
  `⋃ F`.
* `IsPartite ψ H`: `H` is `r`-partite with classes `ψ⁻¹(c)`, `c : Fin r` (every edge meets every
  class exactly once).  With vertex type `Fin m`, `m ≤ n`, this is `H ⊆ K_r^(r)[n]`.
* `edgeImg φ H`, `Avoids 𝒴 φ H`: the edge image of `H` under `φ`, and `𝒴`-avoidance
  (no nonempty `Y ∈ 𝒴` lies inside the edge image).
* `numComp Y`: the number of connected components of the 2-section of `G_Y = (⋃ Y, Y)`.
* `ComponentBound 𝒴 b`: `|𝒴_{y,κ}| ≤ b^{y-κ+1}` for all `y, κ ≥ 1`, where `𝒴_{y,κ}` collects
  the nonempty `Y ∈ 𝒴` with `|⋃ Y| = y` and `κ` components (the hypothesis of Theorem 3.2 and the
  conclusion of Lemma 4.1 of the source proof).
* `βmin r Δ d α'`: the constant `(1 - α') d_r^Δ ∏_{i=2}^{r-1} d_i^{Δ·C(r-1,i-1)}` of
  Proposition 3.1.
-/

namespace CubicSize

open Finset

variable {α β : Type*}

/-- `E` is `r`-uniform. -/
def IsUnif (r : ℕ) (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, e.card = r

/-- `φ` is an injective homomorphism from the edge set `H` into the edge set `X`. -/
def IsEmb [DecidableEq β] (H : Finset (Finset α)) (X : Finset (Finset β)) (φ : α → β) : Prop :=
  Function.Injective φ ∧ ∀ e ∈ H, e.image φ ∈ X

/-- Every vertex lies in at most `Δ` edges of `H`. -/
def HDegLE [DecidableEq α] (Δ : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ

/-- The `r`-density of `H` is at most `θ`: every edge subset `F ⊆ H` with `|F| ≥ 2` satisfies
`|F| - 1 ≤ θ (|⋃ F| - r)`. -/
def DensLE [DecidableEq α] (r : ℕ) (θ : ℝ) (H : Finset (Finset α)) : Prop :=
  ∀ F ⊆ H, 2 ≤ F.card → ((F.card : ℝ) - 1) ≤ θ * (((F.biUnion id).card : ℝ) - r)

/-- `H` is `r`-partite with respect to `ψ`: every edge has `r` vertices, in pairwise distinct
classes (hence meets every class exactly once). -/
def IsPartite {r : ℕ} (ψ : α → Fin r) (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, e.card = r ∧ Set.InjOn ψ (e : Set α)

/-- The edge image `φ(E(H))`. -/
def edgeImg [DecidableEq β] (φ : α → β) (H : Finset (Finset α)) : Finset (Finset β) :=
  H.image (fun e => e.image φ)

/-- `φ` is `𝒴`-avoiding on `H`: no nonempty `Y ∈ 𝒴` is contained in `φ(E(H))`. -/
def Avoids [DecidableEq β] (𝒴 : Finset (Finset (Finset β))) (φ : α → β)
    (H : Finset (Finset α)) : Prop :=
  ∀ Y ∈ 𝒴, Y.Nonempty → ¬ Y ⊆ edgeImg φ H

/-- The 2-section of `G_Y`: the simple graph on the vertex set `⋃ Y` joining two distinct
vertices lying in a common edge of `Y`. -/
def twoSection [DecidableEq β] (Y : Finset (Finset β)) : SimpleGraph (Y.biUnion id) :=
  SimpleGraph.fromRel (fun u v => ∃ e ∈ Y, u.1 ∈ e ∧ v.1 ∈ e)

/-- The number `c(2(G_Y))` of connected components of the 2-section of `G_Y`. -/
noncomputable def numComp [DecidableEq β] (Y : Finset (Finset β)) : ℕ :=
  Nat.card (twoSection Y).ConnectedComponent

/-- `𝒴_{y,κ}`: the nonempty members of `𝒴` with `|V(G_Y)| = y` and `κ` components. -/
noncomputable def compClass [DecidableEq β] (𝒴 : Finset (Finset (Finset β))) (y κ : ℕ) :
    Finset (Finset (Finset β)) := by
  classical
  exact 𝒴.filter (fun Y => Y.Nonempty ∧ (Y.biUnion id).card = y ∧ numComp Y = κ)

/-- `|𝒴_{y,κ}| ≤ b^{y-κ+1}` for all `y, κ ≥ 1`. -/
def ComponentBound [DecidableEq β] (𝒴 : Finset (Finset (Finset β))) (b : ℝ) : Prop :=
  ∀ y κ : ℕ, 1 ≤ y → 1 ≤ κ → ((compClass 𝒴 y κ).card : ℝ) ≤ b ^ (y + 1 - κ)

/-- The `q₀`-weight `w_{q₀}(𝒴) = ∑_{Y ∈ 𝒴} q₀^{|Y|}`. -/
def coverWeight (q₀ : ℝ) (𝒴 : Finset (Finset (Finset β))) : ℝ :=
  ∑ Y ∈ 𝒴, q₀ ^ Y.card

/-- `β_min = (1 - α') d_r^Δ ∏_{i=2}^{r-1} d_i^{Δ·C(r-1,i-1)}` (Proposition 3.1). -/
noncomputable def βmin (r Δ : ℕ) (d : ℕ → ℝ) (α' : ℝ) : ℝ :=
  (1 - α') * d r ^ Δ * ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1))

/-! ## Basic facts -/

/-- `𝒴`-avoidance is inherited by subfamilies of the forbidden family. -/
lemma Avoids.mono [DecidableEq β] {𝒴 𝒴' : Finset (Finset (Finset β))} {φ : α → β}
    {H : Finset (Finset α)} (h : Avoids 𝒴 φ H) (h' : 𝒴' ⊆ 𝒴) : Avoids 𝒴' φ H :=
  fun Y hY hne hsub => h Y (h' hY) hne hsub

/-- `ComponentBound` is monotone in the base. -/
lemma ComponentBound.mono [DecidableEq β] {𝒴 : Finset (Finset (Finset β))} {b b' : ℝ}
    (h : ComponentBound 𝒴 b) (hb : 0 ≤ b) (hbb : b ≤ b') : ComponentBound 𝒴 b' :=
  fun y κ hy hκ => (h y κ hy hκ).trans (pow_le_pow_left₀ hb hbb _)

end CubicSize
