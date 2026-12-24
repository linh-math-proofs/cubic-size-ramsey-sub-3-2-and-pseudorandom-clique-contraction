module

public import Supersat

@[expose] public section

/-! # CoverWeight: divisibility-free cover-weight supersaturation (Lemma 4.1)

Lemma 4.1 of the source proof.  With `C₁` from Theorem 3.2, `δ = (2C₁)^{-r}` and
`C_wt = (2C₁)^{r-1}`: for `θ ≥ 1/(r-1)`, `n ≥ 1`, `N ≥ C₁ n`, an `r`-partite `H` on `Fin m`
(`m ≤ n`) with `Δ(H) ≤ Δ` and `m_(r)(H) ≤ θ`, `q₀ ≥ C_wt N^{-1/θ}`, an `r`-graph `X` on `Fin N`,
and a family `𝒴` of nonempty subsets of `E(X)` covering all copies of `H` in `X` (no
`𝒴`-avoiding embedding): if `w_{q₀}(𝒴) < δ q₀ N^r` then `e(X) ≤ α C(N, r)`.

Proof: work with `n' = ⌊N/C₁⌋` (so `m ≤ n ≤ n'` and `C₁ n' ≤ N < 2 C₁ n'`), prune `𝒴` to the
sets lying inside the edge image of some copy of `H` (each `G_Y` is then a subgraph of a copy of
`H`, so the density bound applies to each component), derive `|𝒴_{y,κ}| ≤ n'^{y-κ+1}` from the
weight bound via the per-set estimate `q₀^{|Y|-1} ≥ n'^{-(y-κ-r+1)}` (component-wise:
`y_i - r ≤ (r-1)(m_i - 1)` and `m_i - 1 ≤ θ (y_i - r)`), and apply `supersat` contrapositively.

* `one_le_q_pow_mul` — the elementary estimate `q₀^k n'^j ≥ 1` when `k ≤ θ j` and `j ≤ (r-1) k`.
* `component_decomp` — the decomposition of `Y` into its `κ` components with the BFS and
  density bounds (combinatorial input).
* `perY_bound` — `n'^r ≤ q₀^{|Y|-1} n'^{y+1-κ}`.
* `coverWeight_supersat` — Lemma 4.1.
-/

namespace CubicSize

open Finset

/-! ## The elementary weight estimate -/

/-- If `q₀ ≥ (2C₁)^{r-1} N^{-1/θ}`, `N ≤ 2 C₁ n'`, `k ≤ θ j` and `j ≤ (r-1) k`, then
`q₀^k n'^j ≥ 1`. -/
private lemma one_le_q_pow_mul {r C₁ N n' : ℕ} {θ q₀ : ℝ} (hθ : 0 < θ) (hN1 : 1 ≤ N)
    (hC : 1 ≤ C₁) (hN2 : N ≤ 2 * C₁ * n')
    (hq : ((2 * C₁ : ℕ) : ℝ) ^ (r - 1) * (N : ℝ) ^ (-(1 / θ)) ≤ q₀) (k j : ℕ)
    (hkj : (k : ℝ) ≤ θ * j) (hjk : j ≤ (r - 1) * k) : 1 ≤ q₀ ^ k * (n' : ℝ) ^ j := by
  set A : ℝ := ((2 * C₁ : ℕ) : ℝ) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact_mod_cast (by omega : 1 ≤ 2 * C₁)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hbase : 0 ≤ A ^ (r - 1) * (N : ℝ) ^ (-(1 / θ)) :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hNpos.le _)
  have h1 : (A ^ (r - 1) * (N : ℝ) ^ (-(1 / θ))) ^ k ≤ q₀ ^ k := pow_le_pow_left₀ hbase hq k
  have h2 : (A ^ (r - 1) * (N : ℝ) ^ (-(1 / θ))) ^ k
      = A ^ ((r - 1) * k) * (N : ℝ) ^ (-(k / θ)) := by
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / θ))) k,
      ← Real.rpow_mul hNpos.le]
    congr 2; ring
  have h3 : (N : ℝ) ^ (-(j : ℝ)) ≤ (N : ℝ) ^ (-(k / θ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1r
    have : (k : ℝ) / θ ≤ j := by rw [div_le_iff₀ hθ]; linarith
    linarith
  have h4 : A ^ j ≤ A ^ ((r - 1) * k) := pow_le_pow_right₀ hA1 hjk
  have h5 : (N : ℝ) ^ (-(j : ℝ)) = ((N : ℝ) ^ j)⁻¹ := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast]
  have hn'pos : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hkey : 1 ≤ A ^ j * ((N : ℝ) ^ j)⁻¹ * (n' : ℝ) ^ j := by
    rw [mul_comm (A ^ j), mul_assoc, ← inv_pow, ← mul_pow, ← mul_pow]
    apply one_le_pow₀
    rw [inv_mul_eq_div, one_le_div hNpos]
    rw [hA]; exact_mod_cast hN2
  calc (1 : ℝ) ≤ A ^ j * ((N : ℝ) ^ j)⁻¹ * (n' : ℝ) ^ j := hkey
    _ ≤ A ^ ((r - 1) * k) * (N : ℝ) ^ (-(k / θ)) * (n' : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4 (h5 ▸ h3) (by positivity) (by positivity))
          (by positivity)
    _ ≤ q₀ ^ k * (n' : ℝ) ^ j := by rw [← h2]; gcongr

/-! ## Component decomposition (combinatorial input) -/

/-- Two vertices of `⋃ Y` lying in a common edge of `Y` are in the same component of the
2-section. -/
private lemma twoSection_mk_eq {β : Type*} [DecidableEq β] {Y : Finset (Finset β)}
    {f : Finset β} (hf : f ∈ Y) (u v : Y.biUnion id) (hu : u.1 ∈ f) (hv : v.1 ∈ f) :
    (twoSection Y).connectedComponentMk u = (twoSection Y).connectedComponentMk v := by
  rw [SimpleGraph.ConnectedComponent.eq]
  by_cases huv : u = v
  · subst huv; rfl
  · apply SimpleGraph.Adj.reachable
    rw [twoSection, SimpleGraph.fromRel_adj]
    exact ⟨huv, Or.inl ⟨f, hf, hu, hv⟩⟩

/-- **Breadth-first edge traversal.**  A nonempty family `F` of `r`-sets in which every
nonempty proper subfamily `S` is met by some edge outside `S` has `|⋃ F| ≤ (r-1)|F| + 1`:
list the edges so that each meets the union of the earlier ones; each adds at most `r - 1`
new vertices. -/
private lemma bfs_card_le {β : Type*} [DecidableEq β] {r : ℕ} {F : Finset (Finset β)}
    (hne : F.Nonempty) (hcard : ∀ f ∈ F, f.card = r)
    (hcut : ∀ S ⊆ F, S.Nonempty → S ≠ F → ∃ g ∈ F, g ∉ S ∧ ∃ x ∈ g, x ∈ S.biUnion id) :
    (F.biUnion id).card ≤ (r - 1) * F.card + 1 := by
  have key : ∀ k, 1 ≤ k → k ≤ F.card →
      ∃ S ⊆ F, S.card = k ∧ (S.biUnion id).card ≤ (r - 1) * k + 1 := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨f, hf⟩ := hne
      refine ⟨{f}, by simpa using hf, by simp, ?_⟩
      simp only [Finset.singleton_biUnion, id, hcard f hf]
      omega
    | succ k hk ih =>
      intro hkF
      obtain ⟨S, hSF, hSk, hSb⟩ := ih (by omega)
      have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
      have hSne' : S ≠ F := by rintro rfl; omega
      obtain ⟨g, hgF, hgS, x, hxg, hxS⟩ := hcut S hSF hSne hSne'
      refine ⟨insert g S, Finset.insert_subset hgF hSF,
        by rw [Finset.card_insert_of_notMem hgS, hSk], ?_⟩
      rw [Finset.biUnion_insert]
      have h1 : (id g ∪ S.biUnion id).card ≤ (g.erase x).card + (S.biUnion id).card := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro z hz
        rw [Finset.mem_union] at hz ⊢
        rcases hz with h | h
        · by_cases hzx : z = x
          · exact Or.inr (hzx ▸ hxS)
          · exact Or.inl (Finset.mem_erase.2 ⟨hzx, h⟩)
        · exact Or.inr h
      rw [Finset.card_erase_of_mem hxg, hcard g hgF] at h1
      rw [Nat.mul_succ]
      omega
  obtain ⟨S, hSF, hSc, hSb⟩ := key F.card (Finset.card_pos.2 hne) le_rfl
  have : S = F := Finset.eq_of_subset_of_card_le hSF (by omega)
  subst this; exact hSb

/-- **Density of a sub-image.**  A nonempty `Z ⊆ φ(E(H))` with `|⋃ Z| ≥ r` satisfies
`|Z| - 1 ≤ θ (|⋃ Z| - r)`: its preimage in `H` has the same numbers of edges and vertices. -/
private lemma sub_density {m N r : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {H : Finset (Finset (Fin m))} (hdens : DensLE r θ H) {φ : Fin m → Fin N}
    (hinj : Function.Injective φ) {Z : Finset (Finset (Fin N))} (hZ : Z ⊆ edgeImg φ H)
    (h1 : 1 ≤ Z.card) (hr : r ≤ (Z.biUnion id).card) :
    ((Z.card - 1 : ℕ) : ℝ) ≤ θ * (((Z.biUnion id).card - r : ℕ) : ℝ) := by
  rw [Nat.cast_sub h1, Nat.cast_sub hr, Nat.cast_one]
  rcases (show Z.card = 1 ∨ 2 ≤ Z.card by omega) with h | h
  · have hr' : (r : ℝ) ≤ ((Z.biUnion id).card : ℝ) := by exact_mod_cast hr
    have : 0 ≤ θ * (((Z.biUnion id).card : ℝ) - r) := mul_nonneg hθ.le (by linarith)
    rw [h, Nat.cast_one, sub_self]; exact this
  · classical
    set F := H.filter (fun g => g.image φ ∈ Z) with hFdef
    have himg : Z = F.image (fun g => g.image φ) := by
      ext f
      simp only [hFdef, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hf
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (hZ hf)
        exact ⟨g, ⟨hg, hf⟩, rfl⟩
      · rintro ⟨g, ⟨_, hg⟩, rfl⟩; exact hg
    have hinj2 : Function.Injective (fun g : Finset (Fin m) => g.image φ) :=
      Finset.image_injective hinj
    have hc : Z.card = F.card := by rw [himg, Finset.card_image_of_injective _ hinj2]
    have hv : (Z.biUnion id).card = (F.biUnion id).card := by
      rw [himg, Finset.image_biUnion]
      have : (F.biUnion fun a => id (a.image φ)) = (F.biUnion id).image φ := by
        rw [Finset.biUnion_image]; rfl
      rw [this, Finset.card_image_of_injective _ hinj]
    rw [hc, hv]
    exact hdens F (Finset.filter_subset _ _) (hc ▸ h)

/-- **Component decomposition.**  A nonempty `Y` inside the edge image of a copy of an
`r`-uniform `H` (`r ≥ 1`) with `m_(r)(H) ≤ θ` splits into its `κ = c(2(G_Y))` components with
`m_i` edges and `y_i` vertices, where `Σ m_i = |Y|`, `Σ y_i = |⋃ Y|`, `m_i ≥ 1`, `y_i ≥ r`,
`y_i - r ≤ (r-1)(m_i - 1)` (breadth-first edge traversal) and `m_i - 1 ≤ θ (y_i - r)`
(density of the preimage component in `H`). -/
private lemma component_decomp {m N r : ℕ} {θ : ℝ} (hθ : 0 < θ) (hr : 1 ≤ r)
    {H : Finset (Finset (Fin m))} {ψ : Fin m → Fin r} (hψ : IsPartite ψ H)
    (hdens : DensLE r θ H) {X : Finset (Finset (Fin N))} {φ : Fin m → Fin N}
    (hφ : IsEmb H X φ) {Y : Finset (Finset (Fin N))} (hne : Y.Nonempty)
    (hsub : Y ⊆ edgeImg φ H) :
    ∃ mB yB : Fin (numComp Y) → ℕ, ∑ i, mB i = Y.card ∧ ∑ i, yB i = (Y.biUnion id).card ∧
      ∀ i, 1 ≤ mB i ∧ r ≤ yB i ∧ yB i - r ≤ (r - 1) * (mB i - 1) ∧
        ((mB i - 1 : ℕ) : ℝ) ≤ θ * ((yB i - r : ℕ) : ℝ) := by
  classical
  -- every edge of `Y` is an `r`-set
  have hcardY : ∀ f ∈ Y, f.card = r := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (hsub hf)
    rw [Finset.card_image_of_injective _ hφ.1]; exact (hψ g hg).1
  have hmemV : ∀ f ∈ Y, ∀ x ∈ f, x ∈ Y.biUnion id := fun f hf x hx =>
    Finset.mem_biUnion.2 ⟨f, hf, hx⟩
  set G := twoSection Y with hG
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  -- the edges of each component
  set Yc : G.ConnectedComponent → Finset (Finset (Fin N)) := fun c =>
    Y.filter (fun f => ∃ v : Y.biUnion id, v.1 ∈ f ∧ G.connectedComponentMk v = c) with hYc
  have hYcY : ∀ c, Yc c ⊆ Y := fun c => Finset.filter_subset _ _
  have hmemc : ∀ c, ∀ f ∈ Yc c, ∀ v : Y.biUnion id, v.1 ∈ f → G.connectedComponentMk v = c := by
    intro c f hf v hv
    obtain ⟨hfY, w, hw, hwc⟩ := Finset.mem_filter.1 hf
    rw [← hwc]; exact twoSection_mk_eq hfY v w hv hw
  have hinYc : ∀ f (hf : f ∈ Y), ∀ x (hx : x ∈ f),
      f ∈ Yc (G.connectedComponentMk ⟨x, hmemV f hf x hx⟩) := by
    intro f hf x hx
    exact Finset.mem_filter.2 ⟨hf, ⟨x, hmemV f hf x hx⟩, hx, rfl⟩
  -- edge partition
  have hYU : Y = Finset.univ.biUnion Yc := by
    ext f; constructor
    · intro hf
      have hfne : f.Nonempty := by rw [← Finset.card_pos, hcardY f hf]; omega
      obtain ⟨x, hx⟩ := hfne
      exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hinYc f hf x hx⟩
    · intro hf
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 hf
      exact hYcY c hc
  have hdisjE : (↑(Finset.univ : Finset G.ConnectedComponent) : Set _).PairwiseDisjoint Yc := by
    intro c _ d _ hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfc hfd
    have hfY := hYcY c hfc
    have hfne : f.Nonempty := by rw [← Finset.card_pos, hcardY f hfY]; omega
    obtain ⟨x, hx⟩ := hfne
    exact hcd ((hmemc c f hfc ⟨x, hmemV f hfY x hx⟩ hx).symm.trans
      (hmemc d f hfd ⟨x, hmemV f hfY x hx⟩ hx))
  -- vertex partition
  have hVU : Y.biUnion id = Finset.univ.biUnion (fun c => (Yc c).biUnion id) := by
    ext x; constructor
    · intro hx
      obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨f, hinYc f hf x hxf, hxf⟩⟩
    · intro hx
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.1 hc
      exact Finset.mem_biUnion.2 ⟨f, hYcY c hf, hxf⟩
  have hdisjV : (↑(Finset.univ : Finset G.ConnectedComponent) : Set _).PairwiseDisjoint
      (fun c => (Yc c).biUnion id) := by
    intro c _ d _ hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxc hxd
    obtain ⟨f, hf, hxf⟩ := Finset.mem_biUnion.1 hxc
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.1 hxd
    have hxV := hmemV f (hYcY c hf) x hxf
    exact hcd ((hmemc c f hf ⟨x, hxV⟩ hxf).symm.trans (hmemc d g hg ⟨x, hxV⟩ hxg))
  -- each component has an edge
  have hYcne : ∀ c, (Yc c).Nonempty := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.1 v.2
      exact ⟨f, Finset.mem_filter.2 ⟨hf, v, hvf, rfl⟩⟩
  -- connectivity of each component, in cut form
  have hcut : ∀ c, ∀ S ⊆ Yc c, S.Nonempty → S ≠ Yc c →
      ∃ g ∈ Yc c, g ∉ S ∧ ∃ x ∈ g, x ∈ S.biUnion id := by
    intro c S hS hSne hSF
    by_contra hno
    push Not at hno
    obtain ⟨f0, hf0⟩ := hSne
    obtain ⟨g0, hg0, hg0S⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hS, hSF⟩)
    obtain ⟨_, u, hu, huc⟩ := Finset.mem_filter.1 (hS hf0)
    obtain ⟨_, v, hv, hvc⟩ := Finset.mem_filter.1 hg0
    have hreach : G.Reachable u v :=
      SimpleGraph.ConnectedComponent.eq.1 (huc.trans hvc.symm)
    obtain ⟨p⟩ := hreach
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {w | w.1 ∈ S.biUnion id}
      (Finset.mem_biUnion.2 ⟨f0, hf0, hu⟩) (hno g0 hg0 hg0S v.1 hv)
    have hadj : (twoSection Y).Adj d.toProd.1 d.toProd.2 := d.adj
    rw [twoSection, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨e, heY, hxe, hye⟩ : ∃ e ∈ Y, d.toProd.1.1 ∈ e ∧ d.toProd.2.1 ∈ e := by
      rcases hadj.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
      · exact ⟨e, he, h1, h2⟩
      · exact ⟨e, he, h2, h1⟩
    simp only [Set.mem_ofPred_eq] at hd1 hd2
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hd1
    have hxc : G.connectedComponentMk d.toProd.1 = c := hmemc c s (hS hs) _ hxs
    have heYc : e ∈ Yc c := Finset.mem_filter.2 ⟨heY, d.toProd.1, hxe, hxc⟩
    by_cases heS : e ∈ S
    · exact hd2 (Finset.mem_biUnion.2 ⟨e, heS, hye⟩)
    · exact hno e heYc heS _ hxe hd1
  -- assemble
  let eqv : Fin (numComp Y) ≃ G.ConnectedComponent := (Finite.equivFin _).symm
  refine ⟨fun i => (Yc (eqv i)).card, fun i => ((Yc (eqv i)).biUnion id).card, ?_, ?_, ?_⟩
  · rw [Equiv.sum_comp eqv (fun c => (Yc c).card)]
    conv_rhs => rw [hYU]
    exact (Finset.card_biUnion hdisjE).symm
  · rw [Equiv.sum_comp eqv (fun c => ((Yc c).biUnion id).card)]
    conv_rhs => rw [hVU]
    exact (Finset.card_biUnion hdisjV).symm
  · intro i
    set c := eqv i
    have h1 : 1 ≤ (Yc c).card := Finset.card_pos.2 (hYcne c)
    have h2 : r ≤ ((Yc c).biUnion id).card := by
      obtain ⟨f, hf⟩ := hYcne c
      rw [← hcardY f (hYcY c hf)]
      exact Finset.card_le_card (fun x hx => Finset.mem_biUnion.2 ⟨f, hf, hx⟩)
    have h3 := bfs_card_le (hYcne c) (fun f hf => hcardY f (hYcY c hf)) (hcut c)
    refine ⟨h1, h2, ?_, sub_density hθ hdens hφ.1 ((hYcY c).trans hsub) h1 h2⟩
    have : (r - 1) * ((Yc c).card - 1) + (r - 1) = (r - 1) * (Yc c).card := by
      rw [← Nat.mul_succ]; congr 1; omega
    show ((Yc c).biUnion id).card - r ≤ (r - 1) * ((Yc c).card - 1)
    omega

/-! ## The per-set estimate -/

/-- Exponent bookkeeping: `S + 1 - κ = (r-1)(κ-1) + (S - κ r) + r` when `S ≥ κ r`. -/
private lemma nat_exp_identity {κ r S : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (hS : κ * r ≤ S) :
    S + 1 - κ = ((r - 1) * (κ - 1) + (S - κ * r)) + r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hS
  simp only [add_tsub_cancel_left]
  have : (1 + t) * (1 + u) + v + 1 - (1 + t) = u * t + v + (1 + u) := by
    have h : (1 + t) * (1 + u) + v + 1 = (u * t + v + (1 + u)) + (1 + t) := by ring
    omega
  exact this

/-- Arithmetic assembly: from the component data, `n'^r ≤ q₀^{M-1} n'^{y+1-κ}`. -/
private lemma perY_arith {r C₁ N n' κ : ℕ} {θ q₀ : ℝ} (hθ : 0 < θ) (hθr : 1 / ((r : ℝ) - 1) ≤ θ)
    (hr : 3 ≤ r) (hN1 : 1 ≤ N) (hC : 1 ≤ C₁) (hN2 : N ≤ 2 * C₁ * n')
    (hq : ((2 * C₁ : ℕ) : ℝ) ^ (r - 1) * (N : ℝ) ^ (-(1 / θ)) ≤ q₀) (hκ : 1 ≤ κ)
    (mB yB : Fin κ → ℕ) (hm : ∀ i, 1 ≤ mB i) (hy : ∀ i, r ≤ yB i)
    (hbfs : ∀ i, yB i - r ≤ (r - 1) * (mB i - 1))
    (hd : ∀ i, ((mB i - 1 : ℕ) : ℝ) ≤ θ * ((yB i - r : ℕ) : ℝ)) :
    (n' : ℝ) ^ r ≤ q₀ ^ ((∑ i, mB i) - 1) * (n' : ℝ) ^ ((∑ i, yB i) + 1 - κ) := by
  have key := one_le_q_pow_mul (r := r) hθ hN1 hC hN2 hq
  have hsm : ∑ i, (mB i - 1) = (∑ i, mB i) - κ := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hm i)]; simp
  have hsy : ∑ i, (yB i - r) = (∑ i, yB i) - κ * r := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hy i)]; simp
  have hMge : κ ≤ ∑ i, mB i := by
    calc κ = ∑ _i : Fin κ, 1 := by simp
      _ ≤ ∑ i, mB i := Finset.sum_le_sum (fun i _ => hm i)
  have hYge : κ * r ≤ ∑ i, yB i := by
    calc κ * r = ∑ _i : Fin κ, r := by simp
      _ ≤ ∑ i, yB i := Finset.sum_le_sum (fun i _ => hy i)
  have hθ1 : (1 : ℝ) ≤ θ * ((r - 1 : ℕ) : ℝ) := by
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    rw [div_le_iff₀ hr1] at hθr
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; linarith
  -- the extra factor `(q₀ n'^{r-1})^{κ-1}`
  have hext : 1 ≤ q₀ ^ 1 * (n' : ℝ) ^ (r - 1) :=
    key 1 (r - 1) (by simpa using hθ1) (by simp)
  have hprod : 1 ≤ ∏ i, (q₀ ^ (mB i - 1) * (n' : ℝ) ^ (yB i - r)) := by
    calc (1 : ℝ) = ∏ _i : Fin κ, (1 : ℝ) := by simp
      _ ≤ ∏ i, (q₀ ^ (mB i - 1) * (n' : ℝ) ^ (yB i - r)) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => key _ _ (hd i) (hbfs i))
  have hE : (∑ i, yB i) + 1 - κ
      = ((r - 1) * (κ - 1) + ∑ i, (yB i - r)) + r := by
    rw [hsy]; exact nat_exp_identity hκ (by omega) hYge
  have hM : (∑ i, mB i) - 1 = (κ - 1) + ∑ i, (mB i - 1) := by rw [hsm]; omega
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hn0 : (0 : ℝ) ≤ (n' : ℝ) ^ r := pow_nonneg (Nat.cast_nonneg _) _
  have hext' : 1 ≤ (q₀ * (n' : ℝ) ^ (r - 1)) ^ (κ - 1) := one_le_pow₀ (by simpa using hext)
  rw [mul_pow, ← pow_mul] at hext'
  have h1 := one_le_mul_of_one_le_of_one_le hext' hprod
  rw [hE, hM, pow_add, pow_add, pow_add]
  calc (n' : ℝ) ^ r = 1 * (n' : ℝ) ^ r := by ring
    _ ≤ _ * (n' : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right h1 hn0
    _ = _ := by ring

/-! ## Lemma 4.1 -/

/-- Counting via weights: if every `Y ∈ 𝒵` has `w₀ ≤ q₀^{|Y|}` then `|𝒵| w₀ ≤ w_{q₀}(𝒵)`. -/
private lemma card_mul_le_coverWeight {β : Type*} {q₀ w₀ : ℝ}
    (𝒵 : Finset (Finset (Finset β))) (h : ∀ Y ∈ 𝒵, w₀ ≤ q₀ ^ Y.card) :
    (𝒵.card : ℝ) * w₀ ≤ coverWeight q₀ 𝒵 := by
  unfold coverWeight
  calc (𝒵.card : ℝ) * w₀ = ∑ _Y ∈ 𝒵, w₀ := by simp
    _ ≤ _ := Finset.sum_le_sum h

/-- `coverWeight` is monotone along subfamilies when `q₀ ≥ 0`. -/
private lemma coverWeight_mono {β : Type*} {q₀ : ℝ} (hq : 0 ≤ q₀)
    {𝒵 𝒴 : Finset (Finset (Finset β))} (h : 𝒵 ⊆ 𝒴) : coverWeight q₀ 𝒵 ≤ coverWeight q₀ 𝒴 :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => pow_nonneg hq _)

/-- **Lemma 4.1** (cover-weight supersaturation). -/
theorem coverWeight_supersat (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) (r Δ : ℕ) (hr : 3 ≤ r)
    (hΔ : 2 ≤ Δ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₁ : ℕ, 2 ≤ C₁ ∧ ∀ θ : ℝ, 1 / ((r : ℝ) - 1) ≤ θ → ∀ n N : ℕ, 1 ≤ n → C₁ * n ≤ N →
      ∀ m : ℕ, m ≤ n → ∀ (H : Finset (Finset (Fin m))) (ψ : Fin m → Fin r), IsPartite ψ H →
        HDegLE Δ H → DensLE r θ H →
      ∀ q₀ : ℝ, ((2 * C₁ : ℕ) : ℝ) ^ (r - 1) * (N : ℝ) ^ (-(1 / θ)) ≤ q₀ →
      ∀ X : Finset (Finset (Fin N)), IsUnif r X →
      ∀ 𝒴 : Finset (Finset (Finset (Fin N))), (∀ Y ∈ 𝒴, Y.Nonempty ∧ Y ⊆ X) →
        (∀ φ : Fin m → Fin N, IsEmb H X φ → ¬ Avoids 𝒴 φ H) →
        coverWeight q₀ 𝒴 < (((2 * C₁ : ℕ) : ℝ) ^ r)⁻¹ * q₀ * (N : ℝ) ^ r →
        (X.card : ℝ) ≤ α * N.choose r := by
  classical
  obtain ⟨C₁, hC₁, hS⟩ := supersat hReg hCount hExt hDense r Δ hr hΔ α hα hα1
  refine ⟨C₁, hC₁, ?_⟩
  intro θ hθr n N hn hN m hm H ψ hψ hdeg hdens q₀ hq₀ X hX 𝒴 h𝒴 hcov hw
  by_contra hlt
  push Not at hlt
  -- parameters
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) hθr
  set n' := N / C₁ with hn'def
  have hC0 : 0 < C₁ := by omega
  have hnn' : n ≤ n' := (Nat.le_div_iff_mul_le hC0).2 (by rw [mul_comm]; exact hN)
  have hN' : C₁ * n' ≤ N := Nat.mul_div_le N C₁
  have hn'1 : 1 ≤ n' := hn.trans hnn'
  have hN1 : 1 ≤ N := by nlinarith
  have hN2 : N ≤ 2 * C₁ * n' := by
    have h1 : N < C₁ * (n' + 1) := by
      rw [hn'def]; exact Nat.lt_mul_div_succ N hC0
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hq0 : 0 < q₀ := lt_of_lt_of_le (mul_pos (pow_pos (by
    have : (1 : ℝ) ≤ ((2 * C₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * C₁)
    linarith) _) (Real.rpow_pos_of_pos hNpos _)) hq₀
  have hn'pos : (0 : ℝ) < n' := by exact_mod_cast hn'1
  -- the weight bound `w_{q₀}(𝒴) < q₀ n'^r`
  have hwt : coverWeight q₀ 𝒴 < q₀ * (n' : ℝ) ^ r := by
    refine lt_of_lt_of_le hw ?_
    have hA : (0 : ℝ) < ((2 * C₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * C₁)
    have hle : (N : ℝ) / ((2 * C₁ : ℕ) : ℝ) ≤ n' := by
      rw [div_le_iff₀ hA]; push_cast; exact_mod_cast (by linarith : N ≤ n' * (2 * C₁))
    calc (((2 * C₁ : ℕ) : ℝ) ^ r)⁻¹ * q₀ * (N : ℝ) ^ r
        = q₀ * ((N : ℝ) / ((2 * C₁ : ℕ) : ℝ)) ^ r := by rw [div_pow]; ring
      _ ≤ q₀ * (n' : ℝ) ^ r := by gcongr
  -- prune `𝒴`
  set 𝒴₀ := 𝒴.filter (fun Y => ∃ φ : Fin m → Fin N, IsEmb H X φ ∧ Y ⊆ edgeImg φ H) with h𝒴₀
  have hCB : ComponentBound 𝒴₀ (n' : ℝ) := by
    intro y κ hy hκ
    set 𝒵 := compClass 𝒴₀ y κ
    have hper : ∀ Y ∈ 𝒵, q₀ * (n' : ℝ) ^ r / (n' : ℝ) ^ (y + 1 - κ) ≤ q₀ ^ Y.card := by
      intro Y hY
      simp only [𝒵, compClass, Finset.mem_filter, h𝒴₀] at hY
      obtain ⟨⟨_, φ, hφ, hsub⟩, hne, hyc, hκc⟩ := hY
      obtain ⟨mB, yB, hmS, hyS, hB⟩ := component_decomp hθ (by omega) hψ hdens hφ hne hsub
      subst hκc
      have hpa := perY_arith (C₁ := C₁) (n' := n') hθ hθr hr hN1 (by omega) hN2 hq₀ hκ mB yB
        (fun i => (hB i).1) (fun i => (hB i).2.1) (fun i => (hB i).2.2.1)
        (fun i => (hB i).2.2.2)
      rw [hmS, hyS, hyc] at hpa
      have hc1 : 1 ≤ Y.card := Finset.card_pos.2 hne
      have hpow : q₀ ^ Y.card = q₀ * q₀ ^ (Y.card - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [div_le_iff₀ (pow_pos hn'pos _), hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpa hq0.le
    have h1 := card_mul_le_coverWeight 𝒵 hper
    have h2 : coverWeight q₀ 𝒵 ≤ coverWeight q₀ 𝒴 :=
      (coverWeight_mono hq0.le (Finset.filter_subset _ _)).trans
        (coverWeight_mono hq0.le (Finset.filter_subset _ _))
    have hP : 0 < q₀ * (n' : ℝ) ^ r := mul_pos hq0 (pow_pos hn'pos _)
    have hE : 0 < (n' : ℝ) ^ (y + 1 - κ) := pow_pos hn'pos _
    have h3 : (𝒵.card : ℝ) * (q₀ * (n' : ℝ) ^ r / (n' : ℝ) ^ (y + 1 - κ))
        < q₀ * (n' : ℝ) ^ r := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hE, mul_comm, mul_lt_mul_iff_right₀ hP] at h3
    exact h3.le
  obtain ⟨φ, hφ, hav⟩ := hS n' N hN' X hX hlt m (hm.trans hnn') H ψ hψ hdeg 𝒴₀ hCB
  refine hcov φ hφ (fun Y hY hne hsub => hav Y ?_ hne hsub)
  exact Finset.mem_filter.2 ⟨hY, φ, hφ, hsub⟩

end CubicSize
