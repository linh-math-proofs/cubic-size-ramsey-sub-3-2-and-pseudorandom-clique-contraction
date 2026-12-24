module

public import EmbedCaseB

@[expose] public section

/-! # EmbedBadAux: counting, telescoping and summation lemmas for Step (d) of Proposition 3.1

Section 3.2 of the source proof, Step (d) (bad `𝒴`-extensions).  Three layers:

* (a) counting: `ebad_witness` (every `φ ∈ 𝓔_bad(U)` contains a nonempty `Y ∈ 𝒴` using an edge
  through `h`) and `ebad_count` (the 2-section BFS union bound over `y = |V(G_Y)|`,
  `κ = c(2(G_Y))`, the root, the other `κ - 1` component roots and the BFS choices);
* (b) telescoping: `sigma_telescopeD`, `|W|` applications of (3.1)–(3.2);
* (c) the real geometric sum: `ebad_sum`, `∑ y ε_*^{y-κ+1} ((r-1)Δ)^{y-κ} β_min^{1-y} s ≤
  (3/2) ε_* β_min s`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Elementary parameter facts -/

lemma alpha_le_one {Δ : ℕ} {α' : ℝ} (h : α' ≤ 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5))
    (hΔ : 1 ≤ Δ) : α' ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
    have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 := one_le_pow₀ h1
  have h3 : 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith

lemma βmin_le_one {Δ : ℕ} {d : ℕ → ℝ} {α' : ℝ} (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1)
    (hα' : 0 < α') (hr : 2 ≤ r) : βmin r Δ d α' ≤ 1 := by
  unfold βmin
  have h1 : d r ^ Δ ≤ 1 := pow_le_one₀ (hd r hr le_rfl).1.le (hd r hr le_rfl).2
  have h0 : 0 ≤ d r ^ Δ := pow_nonneg (hd r hr le_rfl).1.le _
  have hp : ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact pow_nonneg (hd i hi.1 hi.2.le).1.le _
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact pow_le_one₀ (hd i hi.1 hi.2.le).1.le (hd i hi.1 hi.2.le).2
  have hp0 : 0 ≤ ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) := by
    apply Finset.prod_nonneg
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact pow_nonneg (hd i hi.1 hi.2.le).1.le _
  have hA : (1 - α') * d r ^ Δ ≤ 1 := by nlinarith
  rcases le_or_gt ((1 - α') * d r ^ Δ) 0 with hA0 | hA0
  · nlinarith
  · nlinarith

/-! ## (a) Counting -/

/-- Every `φ ∈ 𝓔_bad(U)` contains a nonempty `Y ∈ 𝒴` inside `φ(E(H[U]))`, and `Y` contains the
image of an edge of `H[U]` through `h` (the restriction to `U ∖ {h}` is `𝒴`-avoiding). -/
lemma ebad_witness {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {U : Finset (Fin m)} {h : Fin m} {f : {x // x ∈ U} → Fin N}
    (hf : f ∈ Ebad cls G ψ H 𝒴 U h) :
    ∃ Y ∈ 𝒴, Y.Nonempty ∧ Y ⊆ (edgesInside H U).image (imageOn U f) ∧
      ∃ e ∈ edgesInside H U, h ∈ e ∧ imageOn U f e ∈ Y := by
  classical
  obtain ⟨⟨hcop, hres⟩, hnot⟩ := hf
  have : ∃ Y ∈ 𝒴, Y.Nonempty ∧ Y ⊆ (edgesInside H U).image (imageOn U f) := by
    by_contra hc
    exact hnot ⟨hcop, fun Y hY hne hsub => hc ⟨Y, hY, hne, hsub⟩⟩
  obtain ⟨Y, hY, hne, hsub⟩ := this
  refine ⟨Y, hY, hne, hsub, ?_⟩
  by_contra hc
  refine hres.2 Y hY hne (fun z hz => ?_)
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hsub hz)
  have hhe : h ∉ e := fun hhe => hc ⟨e, he, hhe, hz⟩
  rw [edgesInside, Finset.mem_filter] at he
  have heU : e ⊆ U.erase h := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hxh => hhe (hxh ▸ hx), he.2 hx⟩
  rw [Finset.mem_image]
  refine ⟨e, ?_, imageOn_restrict (Finset.erase_subset h U) f heU⟩
  rw [edgesInside, Finset.mem_filter]
  exact ⟨he.1, heU⟩

/-! ### Homomorphism counting in 2-sections

Generic counting along a spanning order (`hom_count_fixed`, `hom_count_root`), the degree bound
`(r-1)Δ` in the 2-section of `H` (`deg2_le`) and `r · c(2(G_Y)) ≤ |V(G_Y)|` (`comp_card_le`). -/
open scoped Classical in
/-- Spanning-order homomorphism count: maps fixed on a set `S` meeting every component. -/
private lemma hom_count_fixed {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph V) (A : X → X → Prop) [DecidableRel A] (D : ℕ)
    (hA : ∀ a, (univ.filter (A a)).card ≤ D) :
    ∀ (n : ℕ) (S : Finset V), Fintype.card V - S.card = n → (∀ v, ∃ u ∈ S, Γ.Reachable u v) →
      ∀ g0 : V → X,
      (univ.filter (fun g : V → X => (∀ v ∈ S, g v = g0 v) ∧
        ∀ u v, Γ.Adj u v → A (g u) (g v))).card ≤ D ^ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS _ g0
    have hSu : S = univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S; omega)
    subst hSu
    calc _ ≤ ({g0} : Finset (V → X)).card := by
          apply Finset.card_le_card
          intro g hg
          rw [Finset.mem_filter] at hg
          rw [Finset.mem_singleton]
          funext v; exact hg.2.1 v (Finset.mem_univ v)
      _ = D ^ 0 := by simp
  | succ n ih =>
    intro S hS hreach g0
    have hne : ∃ v, v ∉ S := by
      by_contra hc
      push Not at hc
      have : S = univ := Finset.eq_univ_iff_forall.mpr hc
      rw [this, Finset.card_univ] at hS; omega
    obtain ⟨v, hv⟩ := hne
    obtain ⟨u, hu, hruv⟩ := hreach v
    obtain ⟨p⟩ := hruv
    obtain ⟨dt, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) hu hv
    set a := dt.fst
    set b := dt.snd
    have hab : Γ.Adj a b := dt.adj
    have hbS : b ∉ S := hd2
    have hS' : Fintype.card V - (insert b S).card = n := by
      rw [Finset.card_insert_of_notMem hbS]; omega
    have hreach' : ∀ w, ∃ u ∈ insert b S, Γ.Reachable u w := by
      intro w
      obtain ⟨u, hu, h⟩ := hreach w
      exact ⟨u, Finset.mem_insert_of_mem hu, h⟩
    calc _ ≤ ((univ.filter (A (g0 a))).biUnion (fun x =>
            univ.filter (fun g : V → X => (∀ w ∈ insert b S, g w = Function.update g0 b x w) ∧
              ∀ u v, Γ.Adj u v → A (g u) (g v)))).card := by
          apply Finset.card_le_card
          intro g hg
          rw [Finset.mem_filter] at hg
          rw [Finset.mem_biUnion]
          refine ⟨g b, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have := hg.2.2 a b hab
            rwa [hg.2.1 a hd1] at this
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, hg.2.2⟩
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · simp
            · have : w ≠ b := fun h => hbS (h ▸ hw)
              rw [Function.update_of_ne this]; exact hg.2.1 w hw
      _ ≤ ∑ x ∈ univ.filter (A (g0 a)), D ^ n := by
          apply Finset.card_biUnion_le.trans
          apply Finset.sum_le_sum
          intro x _
          exact ih (insert b S) hS' hreach' _
      _ ≤ D ^ (n + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (hA _)

open scoped Classical in
/-- Rooted homomorphism count: maps sending `v₀ ↦ x₀` and `Γ`-edges into `A`, at most
`|X|^{κ-1} D^{|V|-κ}` with `κ` the number of components of `Γ`. -/
private lemma hom_count_root {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph V) (A : X → X → Prop) [DecidableRel A] (D : ℕ)
    (hA : ∀ a, (univ.filter (A a)).card ≤ D) (v0 : V) (x0 : X) :
    (univ.filter (fun g : V → X => g v0 = x0 ∧ ∀ u v, Γ.Adj u v → A (g u) (g v))).card ≤
      Fintype.card X ^ (Nat.card Γ.ConnectedComponent - 1) *
        D ^ (Fintype.card V - Nat.card Γ.ConnectedComponent) := by
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  set c0 := Γ.connectedComponentMk v0
  let rep : Γ.ConnectedComponent → V := fun c => if c = c0 then v0 else Quot.out c
  have hrep : ∀ c, Γ.connectedComponentMk (rep c) = c := by
    intro c
    by_cases hc : c = c0
    · simp only [rep, hc, ite_true, c0]
    · simp only [rep, hc, ite_false]; exact Quot.out_eq c
  have hrepinj : Function.Injective rep := fun a b hab => by
    rw [← hrep a, ← hrep b, hab]
  set R := univ.image rep with hR
  have hRc : R.card = Nat.card Γ.ConnectedComponent := by
    rw [hR, Finset.card_image_of_injective _ hrepinj, Finset.card_univ, Nat.card_eq_fintype_card]
  have hv0R : v0 ∈ R := Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, by simp [rep]⟩
  have hreach : ∀ v, ∃ u ∈ R, Γ.Reachable u v := by
    intro v
    refine ⟨rep (Γ.connectedComponentMk v), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact SimpleGraph.ConnectedComponent.eq.mp (hrep _)
  set s := univ.filter (fun g : V → X => g v0 = x0 ∧ ∀ u v, Γ.Adj u v → A (g u) (g v))
  let π : (V → X) → ({w // w ∈ R.erase v0} → X) := fun g w => g w.1
  have hfib : ∀ a ∈ s.image π, (s.filter (fun g => π g = a)).card ≤
      D ^ (Fintype.card V - Nat.card Γ.ConnectedComponent) := by
    intro a ha
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp ha
    calc _ ≤ (univ.filter (fun g : V → X => (∀ v ∈ R, g v = g0 v) ∧
          ∀ u v, Γ.Adj u v → A (g u) (g v))).card := by
          apply Finset.card_le_card
          intro g hg
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg0 ⊢
          refine ⟨fun v hv => ?_, hg.1.2⟩
          by_cases hvv : v = v0
          · rw [hvv, hg.1.1, hg0.1]
          · have := congrFun hg.2 ⟨v, Finset.mem_erase.mpr ⟨hvv, hv⟩⟩
            exact this
      _ ≤ _ := hom_count_fixed Γ A D hA _ R (by rw [hRc]) hreach g0
  have himg : (s.image π).card ≤ Fintype.card X ^ (Nat.card Γ.ConnectedComponent - 1) := by
    calc (s.image π).card ≤ (univ : Finset ({w // w ∈ R.erase v0} → X)).card :=
          Finset.card_le_univ _
      _ = _ := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Finset.card_erase_of_mem hv0R, hRc]
  calc s.card ≤ D ^ (Fintype.card V - Nat.card Γ.ConnectedComponent) * (s.image π).card :=
        Finset.card_le_mul_card_image s (f := π) _ hfib
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ himg

/-- Degree in the 2-section of `H`: at most `(r-1)Δ`. -/
private lemma deg2_le {m r Δ : ℕ} {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (a : Fin m) :
    (univ.filter (fun b => a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e)).card ≤ (r - 1) * Δ := by
  classical
  calc _ ≤ ((H.filter (fun e => a ∈ e)).biUnion (fun e => e.erase a)).card := by
        apply Finset.card_le_card
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨hab, e, he, hae, hbe⟩ := hb
        rw [Finset.mem_biUnion]
        exact ⟨e, Finset.mem_filter.mpr ⟨he, hae⟩, Finset.mem_erase.mpr ⟨Ne.symm hab, hbe⟩⟩
    _ ≤ ∑ e ∈ H.filter (fun e => a ∈ e), (e.erase a).card := Finset.card_biUnion_le
    _ = ∑ e ∈ H.filter (fun e => a ∈ e), (r - 1) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.card_erase_of_mem he.2, (hψ e he.1).1]
    _ ≤ (r - 1) * Δ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (hdeg a)

/-- If every edge of `Y` has `r` vertices then each component of `2(G_Y)` contains a whole
edge, so `r · c(2(G_Y)) ≤ |V(G_Y)|`. -/
private lemma comp_card_le {β : Type*} [DecidableEq β] {r : ℕ} (Y : Finset (Finset β))
    (hY : ∀ e ∈ Y, e.card = r) : r * numComp Y ≤ (Y.biUnion id).card := by
  classical
  set Γ := twoSection Y
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  have hfib : ∀ c : Γ.ConnectedComponent,
      r ≤ (univ.filter (fun v => Γ.connectedComponentMk v = c)).card := by
    intro c
    obtain ⟨v0, rfl⟩ := Quot.exists_rep c
    obtain ⟨e, he, hv0e⟩ := Finset.mem_biUnion.mp v0.2
    rw [← hY e he]
    calc e.card ≤ ((univ.filter (fun v => Γ.connectedComponentMk v =
          Γ.connectedComponentMk v0)).map (Function.Embedding.subtype _)).card := by
          apply Finset.card_le_card
          intro x hx
          have hxV : x ∈ Y.biUnion id := Finset.mem_biUnion.mpr ⟨e, he, hx⟩
          rw [Finset.mem_map]
          refine ⟨⟨x, hxV⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply SimpleGraph.ConnectedComponent.eq.mpr
          by_cases hxv : (⟨x, hxV⟩ : {v // v ∈ Y.biUnion id}) = v0
          · rw [hxv]
          · apply SimpleGraph.Adj.reachable
            rw [show Γ = twoSection Y from rfl, twoSection, SimpleGraph.fromRel_adj]
            exact ⟨hxv, Or.inl ⟨e, he, hx, hv0e⟩⟩
      _ = _ := Finset.card_map _
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset {v // v ∈ Y.biUnion id}))
    (t := (univ : Finset Γ.ConnectedComponent)) (f := Γ.connectedComponentMk)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_coe] at hsum
  rw [hsum, numComp, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c _
  convert hfib c

/-! ### Bad extensions witnessed by a fixed `Y` -/


open scoped Classical in
/-- The maps `φ ∈ 𝓔_bad(U)` with `Y ⊆ φ(E(H[U]))` and `φ(e) ∈ Y` for an edge `e ∋ h`. -/
private noncomputable def badWit (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (Y : Finset (Finset (Fin N))) :
    Finset ({x // x ∈ U} → Fin N) :=
  univ.filter (fun f => f ∈ Ebad cls G ψ H 𝒴 U h ∧
    Y ⊆ (edgesInside H U).image (imageOn U f) ∧
    ∃ e ∈ edgesInside H U, h ∈ e ∧ imageOn U f e ∈ Y)

/-- The inverse `φ⁻¹ : V(G_Y) → U` (meaningful when `V(G_Y) ⊆ φ(U)`). -/
private noncomputable def ginv {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    (f : {x // x ∈ U} → Fin N) (Y : Finset (Finset (Fin N))) :
    {v // v ∈ Y.biUnion id} → {x // x ∈ U} :=
  fun v => @Function.invFun _ _ ⟨⟨h, hh⟩⟩ f v.1

/-- Adjacency in the 2-section of `H`. -/
private def adjH (H : Finset (Finset (Fin m))) (a b : Fin m) : Prop :=
  a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e

open scoped Classical in
private lemma badWit_facts {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    (hψ : IsPartite ψ H) {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    {Y : Finset (Finset (Fin N))} {f : {x // x ∈ U} → Fin N}
    (hf : f ∈ badWit cls G ψ H 𝒴 U h Y) :
    Function.Injective f ∧ (∀ e ∈ Y, e.card = r) ∧
      (∀ v, f (ginv hh f Y v) = v.1) ∧ (∃ v, (ginv hh f Y v).1 = h) ∧
      (∀ u v, (twoSection Y).Adj u v → adjH H (ginv hh f Y u).1 (ginv hh f Y v).1) ∧
      resErase U h f ∈ Phi cls G ψ H 𝒴 (U.erase h) := by
  simp only [badWit, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  obtain ⟨⟨⟨hcop, hres⟩, -⟩, hsub, e0, he0, hhe0, he0Y⟩ := hf
  have hinj : Function.Injective f := hcop.1
  have hYe : ∀ e ∈ Y, ∃ e' ∈ edgesInside H U, imageOn U f e' = e := fun e he =>
    Finset.mem_image.mp (hsub he)
  have hrange : ∀ v : {v // v ∈ Y.biUnion id}, ∃ x, f x = v.1 := by
    intro v
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp v.2
    obtain ⟨e', -, rfl⟩ := hYe e he
    obtain ⟨x, -, hx⟩ := (mem_imageOn f e' v.1).mp hve
    exact ⟨x, hx⟩
  have hfg : ∀ v, f (ginv hh f Y v) = v.1 := fun v =>
    @Function.invFun_eq _ _ ⟨⟨h, hh⟩⟩ f v.1 (hrange v)
  have hgf : ∀ x v, f x = v.1 → ginv hh f Y v = x := fun x v hx =>
    hinj ((hfg v).trans hx.symm)
  refine ⟨hinj, ?_, hfg, ?_, ?_, hres⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := hYe e he
    rw [edgesInside, Finset.mem_filter] at he'
    rw [card_imageOn hinj he'.2, (hψ e' he'.1).1]
  · have hmem : f ⟨h, hh⟩ ∈ imageOn U f e0 := (mem_imageOn f e0 _).mpr ⟨⟨h, hh⟩, hhe0, rfl⟩
    refine ⟨⟨f ⟨h, hh⟩, Finset.mem_biUnion.mpr ⟨_, he0Y, hmem⟩⟩, ?_⟩
    rw [hgf ⟨h, hh⟩ _ rfl]
  · intro u v huv
    rw [twoSection, SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne, hrel⟩ := huv
    have key : ∀ a b : {v // v ∈ Y.biUnion id}, (∃ e ∈ Y, a.1 ∈ e ∧ b.1 ∈ e) →
        ∃ e ∈ H, (ginv hh f Y a).1 ∈ e ∧ (ginv hh f Y b).1 ∈ e := by
      rintro a b ⟨e, he, hae, hbe⟩
      obtain ⟨e', he', rfl⟩ := hYe e he
      rw [edgesInside, Finset.mem_filter] at he'
      obtain ⟨xa, hxa, hfa⟩ := (mem_imageOn f e' a.1).mp hae
      obtain ⟨xb, hxb, hfb⟩ := (mem_imageOn f e' b.1).mp hbe
      rw [hgf xa a hfa, hgf xb b hfb]
      exact ⟨e', he'.1, hxa, hxb⟩
    refine ⟨fun heq => hne ?_, ?_⟩
    · apply Subtype.ext
      rw [← hfg u, ← hfg v, Subtype.ext heq]
    · rcases hrel with hr | hr
      · exact key u v hr
      · obtain ⟨e, he, h1, h2⟩ := key v u hr
        exact ⟨e, he, h2, h1⟩

open scoped Classical in
/-- Fibre bound: the maps in `badWit Y` with a prescribed inverse `φ⁻¹|_{V(G_Y)} = a` inject
into `Φ_𝒴((U ∖ {h}) ∖ W)`, `W = a(V(G_Y)) ∖ {h}`, `|W| = y - 1`. -/
private lemma badWit_fibre {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    (hψ : IsPartite ψ H) {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    (M : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ W ⊆ U.erase h, (sigma cls G ψ H 𝒴 (U.erase h \ W) : ℝ) ≤ M W.card)
    (Y : Finset (Finset (Fin N))) (a : {v // v ∈ Y.biUnion id} → Fin m) :
    (((badWit cls G ψ H 𝒴 U h Y).filter
      (fun f => (fun v => (ginv hh f Y v).1) = a)).card : ℝ) ≤ M ((Y.biUnion id).card - 1) := by
  set F := (badWit cls G ψ H 𝒴 U h Y).filter (fun f => (fun v => (ginv hh f Y v).1) = a)
  rcases F.eq_empty_or_nonempty with hF | ⟨f0, hf0⟩
  · rw [hF, Finset.card_empty, Nat.cast_zero]; exact hM0 _
  have hf0' := Finset.mem_filter.mp hf0
  obtain ⟨-, -, hfg0, ⟨v0, hv0⟩, -, -⟩ := badWit_facts hψ hh hf0'.1
  have ha : ∀ v, a v = (ginv hh f0 Y v).1 := fun v => (congrFun hf0'.2 v).symm
  have hainj : Function.Injective a := by
    intro u v huv
    apply Subtype.ext
    rw [← hfg0 u, ← hfg0 v, Subtype.ext ((ha u).symm.trans (huv.trans (ha v)))]
  set W := (univ.image a).erase h with hWdef
  have hhim : h ∈ univ.image a := Finset.mem_image.mpr ⟨v0, Finset.mem_univ _, (ha v0).trans hv0⟩
  have hWU : W ⊆ U.erase h := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx.2
    exact ⟨hx.1, by rw [ha v]; exact (ginv hh f0 Y v).2⟩
  have hWc : W.card = (Y.biUnion id).card - 1 := by
    rw [hWdef, Finset.card_erase_of_mem hhim, Finset.card_image_of_injective _ hainj,
      Finset.card_univ, Fintype.card_coe]
  set T := U.erase h \ W
  let ρ : ({x // x ∈ U} → Fin N) → ({x // x ∈ T} → Fin N) := fun f x =>
    resErase U h f ⟨x.1, Finset.sdiff_subset x.2⟩
  have hmaps : ∀ f ∈ (F : Set ({x // x ∈ U} → Fin N)), ρ f ∈ Phi cls G ψ H 𝒴 T := by
    intro f hf
    have hf' := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
    obtain ⟨-, -, -, -, -, hres⟩ := badWit_facts hψ hh hf'.1
    exact Phi_restrict cls G ψ H 𝒴 Finset.sdiff_subset hres
  have hinjOn : Set.InjOn ρ (F : Set ({x // x ∈ U} → Fin N)) := by
    intro f1 hf1 f2 hf2 h12
    have hf1' := Finset.mem_filter.mp (Finset.mem_coe.mp hf1)
    have hf2' := Finset.mem_filter.mp (Finset.mem_coe.mp hf2)
    obtain ⟨-, -, hfg1, -⟩ := badWit_facts hψ hh hf1'.1
    obtain ⟨-, -, hfg2, -⟩ := badWit_facts hψ hh hf2'.1
    funext x
    by_cases hxT : x.1 ∈ T
    · exact congrFun h12 ⟨x.1, hxT⟩
    · have hxim : x.1 ∈ univ.image a := by
        by_contra hc
        apply hxT
        rw [Finset.mem_sdiff, Finset.mem_erase]
        refine ⟨⟨fun hxh => hc (hxh ▸ hhim), x.2⟩, fun hxW => hc (Finset.mem_of_mem_erase hxW)⟩
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hxim
      have e1 : ginv hh f1 Y v = x := Subtype.ext ((congrFun hf1'.2 v).trans hv)
      have e2 : ginv hh f2 Y v = x := Subtype.ext ((congrFun hf2'.2 v).trans hv)
      calc f1 x = f1 (ginv hh f1 Y v) := by rw [e1]
        _ = v.1 := hfg1 v
        _ = f2 (ginv hh f2 Y v) := (hfg2 v).symm
        _ = f2 x := by rw [e2]
  have h1 : (F.card : ℝ) ≤ (sigma cls G ψ H 𝒴 T : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard_of_injOn ρ hmaps hinjOn
  calc (F.card : ℝ) ≤ _ := h1
    _ ≤ M W.card := hM W hWU
    _ = _ := by rw [hWc]

open scoped Classical in
/-- Number of admissible inverses `a : V(G_Y) → [m]` hitting `h` and sending 2-section edges of
`G_Y` to 2-section edges of `H`: at most `y · m^{κ-1} ((r-1)Δ)^{y-κ}`. -/
private lemma homSet_card {Δ : ℕ} {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (Y : Finset (Finset (Fin N))) (h : Fin m) :
    (univ.filter (fun a : {v // v ∈ Y.biUnion id} → Fin m => (∃ v, a v = h) ∧
      ∀ u v, (twoSection Y).Adj u v → adjH H (a u) (a v))).card ≤
      (Y.biUnion id).card * (m ^ (numComp Y - 1) * ((r - 1) * Δ) ^ ((Y.biUnion id).card -
        numComp Y)) := by
  calc _ ≤ (univ.biUnion (fun v0 : {v // v ∈ Y.biUnion id} =>
        univ.filter (fun a : {v // v ∈ Y.biUnion id} → Fin m => a v0 = h ∧
          ∀ u v, (twoSection Y).Adj u v → adjH H (a u) (a v)))).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ha ⊢
        obtain ⟨⟨v0, hv0⟩, hadj⟩ := ha
        exact ⟨v0, hv0, hadj⟩
    _ ≤ ∑ v0 : {v // v ∈ Y.biUnion id}, (m ^ (numComp Y - 1) *
          ((r - 1) * Δ) ^ ((Y.biUnion id).card - numComp Y)) := by
        apply Finset.card_biUnion_le.trans
        apply Finset.sum_le_sum
        intro v0 _
        have := hom_count_root (twoSection Y) (adjH H) ((r - 1) * Δ)
          (fun a => by convert deg2_le hψ hdeg a using 3; rfl) v0 h
        rw [Fintype.card_fin, Fintype.card_coe] at this
        convert this using 3 <;> rfl
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

open scoped Classical in
/-- Per-witness bound `|badWit Y| ≤ y · m^{κ-1} ((r-1)Δ)^{y-κ} · M(y-1)`. -/
private lemma badWit_card {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (M : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ W ⊆ U.erase h, (sigma cls G ψ H 𝒴 (U.erase h \ W) : ℝ) ≤ M W.card)
    (Y : Finset (Finset (Fin N))) :
    ((badWit cls G ψ H 𝒴 U h Y).card : ℝ) ≤
      ((Y.biUnion id).card : ℝ) * (m : ℝ) ^ (numComp Y - 1) *
        (((r - 1) * Δ : ℕ) : ℝ) ^ ((Y.biUnion id).card - numComp Y) *
          M ((Y.biUnion id).card - 1) := by
  set S := badWit cls G ψ H 𝒴 U h Y
  let π : ({x // x ∈ U} → Fin N) → ({v // v ∈ Y.biUnion id} → Fin m) :=
    fun f v => (ginv hh f Y v).1
  have hsub : S.image π ⊆ univ.filter (fun a : {v // v ∈ Y.biUnion id} → Fin m =>
      (∃ v, a v = h) ∧ ∀ u v, (twoSection Y).Adj u v → adjH H (a u) (a v)) := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, -, -, hv, hadj, -⟩ := badWit_facts hψ hh hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, hadj⟩
  have hcardG := (Finset.card_le_card hsub).trans (homSet_card hψ hdeg Y h)
  calc (S.card : ℝ) = ∑ a ∈ S.image π, ((S.filter (fun f => π f = a)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image π S]; push_cast; rfl
    _ ≤ ∑ a ∈ S.image π, M ((Y.biUnion id).card - 1) := by
        apply Finset.sum_le_sum
        intro a _
        exact badWit_fibre hψ hh M hM0 hM Y a
    _ = ((S.image π).card : ℝ) * M ((Y.biUnion id).card - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Y.biUnion id).card * (m ^ (numComp Y - 1) * ((r - 1) * Δ) ^
          ((Y.biUnion id).card - numComp Y)) : ℕ) : ℝ) * M ((Y.biUnion id).card - 1) := by
        apply mul_le_mul_of_nonneg_right _ (hM0 _)
        exact_mod_cast hcardG
    _ = _ := by push_cast; ring

open scoped Classical in
/-- Shape constraints for a witness `Y` of some bad extension: `1 ≤ y ≤ m`, `1 ≤ κ`, `rκ ≤ y`. -/
private lemma badWit_shape {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    (hψ : IsPartite ψ H) (hr : 1 ≤ r) {U : Finset (Fin m)} {h : Fin m} (hh : h ∈ U)
    {Y : Finset (Finset (Fin N))} (hYne : Y.Nonempty) {f : {x // x ∈ U} → Fin N}
    (hf : f ∈ badWit cls G ψ H 𝒴 U h Y) :
    1 ≤ (Y.biUnion id).card ∧ (Y.biUnion id).card ≤ m ∧ 1 ≤ numComp Y ∧
      r * numComp Y ≤ (Y.biUnion id).card := by
  obtain ⟨-, hcard, hfg, -, -, -⟩ := badWit_facts hψ hh hf
  obtain ⟨e, he⟩ := hYne
  have hene : e.Nonempty := Finset.card_pos.mp (by rw [hcard e he]; omega)
  obtain ⟨x, hx⟩ := hene
  have hxV : x ∈ Y.biUnion id := Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  have hinj : Function.Injective (fun v : {v // v ∈ Y.biUnion id} => (ginv hh f Y v).1) := by
    intro u v huv
    apply Subtype.ext
    rw [← hfg u, ← hfg v, Subtype.ext huv]
  refine ⟨Finset.card_pos.mpr ⟨x, hxV⟩, ?_, ?_, comp_card_le Y hcard⟩
  · have := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_coe, Fintype.card_fin] at this
  · have : Nonempty (twoSection Y).ConnectedComponent :=
      ⟨(twoSection Y).connectedComponentMk ⟨x, hxV⟩⟩
    exact Nat.card_pos

/-- The union bound of `ebad_count`, assuming the witness property. -/
private lemma ebad_count' {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) (M : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ W ⊆ U.erase h, (sigma cls G ψ H 𝒴 (U.erase h \ W) : ℝ) ≤ M W.card)
    (hwit : ∀ f ∈ Ebad cls G ψ H 𝒴 U h, ∃ Y ∈ 𝒴, Y.Nonempty ∧
      Y ⊆ (edgesInside H U).image (imageOn U f) ∧
      ∃ e ∈ edgesInside H U, h ∈ e ∧ imageOn U f e ∈ Y) :
    ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤
      ∑ y ∈ Finset.Icc 1 m, ∑ κ ∈ (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y),
        ((compClass 𝒴 y κ).card : ℝ) * y * (m : ℝ) ^ (κ - 1) *
          (((r - 1) * Δ : ℕ) : ℝ) ^ (y - κ) * M (y - 1) := by
  classical
  have hψ := hB.hψ
  have hdeg := hB.hdeg
  have hr1 : 1 ≤ r := by have := hB.hr; omega
  set T := 𝒴.filter (fun Y => Y.Nonempty)
  set bw := fun Y => badWit cls G ψ H 𝒴 U h Y
  let Φ : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.1 : ℝ) * (m : ℝ) ^ (p.2 - 1) *
    (((r - 1) * Δ : ℕ) : ℝ) ^ (p.1 - p.2) * M (p.1 - 1)
  let key : Finset (Finset (Fin N)) → (Σ _ : ℕ, ℕ) := fun Y =>
    ⟨(Y.biUnion id).card, numComp Y⟩
  set I := (Finset.Icc 1 m).sigma (fun y => (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y))
  set T' := T.filter (fun Y => (bw Y).Nonempty)
  -- Step 1: union over witnesses.
  have h1 : ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤ ∑ Y ∈ T, ((bw Y).card : ℝ) := by
    have hsub : Ebad cls G ψ H 𝒴 U h ⊆ ↑(T.biUnion bw) := by
      intro f hf
      obtain ⟨Y, hY, hne, hsub, hedge⟩ := hwit f hf
      rw [Finset.coe_biUnion]
      refine Set.mem_iUnion₂.mpr ⟨Y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hY, hne⟩), ?_⟩
      simp only [bw, badWit, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hf, hsub, hedge⟩
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    calc ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤ ((T.biUnion bw).card : ℝ) := by exact_mod_cast this
      _ ≤ _ := by exact_mod_cast Finset.card_biUnion_le
  -- Step 2: restrict to witnesses that occur and bound each term.
  have h2 : ∑ Y ∈ T, ((bw Y).card : ℝ) ≤ ∑ Y ∈ T', Φ (key Y) := by
    rw [← Finset.sum_filter_of_ne (p := fun Y => (bw Y).Nonempty) (fun Y _ hY => by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc] at hY; simp at hY)]
    apply Finset.sum_le_sum
    intro Y _
    exact badWit_card hψ hdeg hh M hM0 hM Y
  -- Step 3: regroup by `(y, κ)`.
  have hmaps : ∀ Y ∈ T', key Y ∈ I := by
    intro Y hY
    obtain ⟨hYT, f, hf⟩ := Finset.mem_filter.mp hY
    have hne := (Finset.mem_filter.mp hYT).2
    obtain ⟨hy1, hym, hκ1, hrκ⟩ := badWit_shape hψ hr1 hh hne hf
    simp only [key, I, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨⟨hy1, hym⟩, ⟨hκ1, ?_⟩, hrκ⟩
    have : numComp Y ≤ r * numComp Y := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hΦ0 : ∀ p, 0 ≤ Φ p := fun p => by
    have := hM0 (p.1 - 1); positivity
  have h3 : ∑ Y ∈ T', Φ (key Y) ≤ ∑ p ∈ I, ((compClass 𝒴 p.1 p.2).card : ℝ) * Φ p := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro p _
    calc ∑ Y ∈ T' with key Y = p, Φ (key Y) = ∑ Y ∈ T' with key Y = p, Φ p := by
          apply Finset.sum_congr rfl
          intro Y hY; rw [(Finset.mem_filter.mp hY).2]
      _ = ((T'.filter (fun Y => key Y = p)).card : ℝ) * Φ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hΦ0 p)
          exact_mod_cast Finset.card_le_card (by
            intro Y hY
            obtain ⟨hYT', hk⟩ := Finset.mem_filter.mp hY
            have hYT := (Finset.mem_filter.mp hYT').1
            obtain ⟨hY𝒴, hne⟩ := Finset.mem_filter.mp hYT
            obtain ⟨p1, p2⟩ := p
            simp only [key, Sigma.mk.injEq, heq_eq_eq] at hk
            simp only [compClass, Finset.mem_filter]
            exact ⟨hY𝒴, hne, hk.1, hk.2⟩)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro κ _
        simp only [Φ]; ring

/-- **2-section BFS union bound.**  For any `M` bounding `σ((U ∖ {h}) ∖ W)` in terms of `|W|`:
`|𝓔_bad(U)| ≤ ∑_{y ≤ m} ∑_{1 ≤ κ, rκ ≤ y} |𝒴_{y,κ}| · y · m^{κ-1} · ((r-1)Δ)^{y-κ} · M(y-1)`.

Each `φ ∈ 𝓔_bad(U)` has a witness `Y ∈ 𝒴_{y,κ}` (`ebad_witness`); every component of the
2-section of `G_Y` contains an `r`-edge, so `rκ ≤ y`, and `V(G_Y) ⊆ φ(U)`, so `y ≤ m`.  For fixed
`Y`, `ρ = φ|_{φ⁻¹ V(G_Y)}` is fixed by `ρ(h)` (`≤ y` choices), the preimages of the other
`κ - 1` component roots (`≤ m` choices each) and a BFS in the 2-section of `H` (degree
`≤ (r-1)Δ`); the remaining map lies in `Φ_𝒴((U ∖ {h}) ∖ W)`, `|W| = y - 1`. -/
lemma ebad_count {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) (M : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M k)
    (hM : ∀ W ⊆ U.erase h, (sigma cls G ψ H 𝒴 (U.erase h \ W) : ℝ) ≤ M W.card) :
    ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤
      ∑ y ∈ Finset.Icc 1 m, ∑ κ ∈ (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y),
        ((compClass 𝒴 y κ).card : ℝ) * y * (m : ℝ) ^ (κ - 1) *
          (((r - 1) * Δ : ℕ) : ℝ) ^ (y - κ) * M (y - 1) :=
  ebad_count' hB U h hh M hM0 hM (fun _ hf => ebad_witness hf)

/-! ## (b) Telescoping (3.1)–(3.2) -/

/-- `|W|` applications of (3.1) and (3.2) inside a strict subset `T ⊂ U`:
`(β_min s)^{|W|} σ(T ∖ W) ≤ σ(T)` for `W ⊆ T`. -/
lemma sigma_telescopeD {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    {U T : Finset (Fin m)} (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) (hTU : T ⊂ U) :
    ∀ W ⊆ T, (βmin r Δ d α' * s) ^ W.card * (sigma cls G ψ H 𝒴 (T \ W) : ℝ) ≤
      sigma cls G ψ H 𝒴 T := by
  classical
  have hα1 : α' ≤ 1 := alpha_le_one hB.hα'1 (by have := hB.hΔ; omega)
  have hb0 : 0 ≤ βmin r Δ d α' * s := by linarith [hB.hs]
  intro W
  induction W using Finset.induction_on with
  | empty => intro _; simp
  | @insert a W haW ih =>
    intro hW
    have hW' : W ⊆ T := (Finset.subset_insert a W).trans hW
    have haT : a ∈ T \ W := Finset.mem_sdiff.mpr ⟨hW (Finset.mem_insert_self a W), haW⟩
    have hsub : T \ W ⊂ U := lt_of_le_of_lt (Finset.sdiff_subset) hTU
    have hstep := IH (T \ W) hsub a haT
    have hfac := step_factor_ge (s := s) (by have := hB.hr; omega) hB.hψ hB.hdeg hB.hd hα1 (T \ W) a haT
    rw [Finset.sdiff_insert, Finset.card_insert_of_notMem haW, pow_succ]
    have h0 : (0 : ℝ) ≤ (sigma cls G ψ H 𝒴 ((T \ W).erase a) : ℝ) := Nat.cast_nonneg _
    have h1 : βmin r Δ d α' * s * (sigma cls G ψ H 𝒴 ((T \ W).erase a) : ℝ) ≤
        sigma cls G ψ H 𝒴 (T \ W) := by nlinarith
    have hp : 0 ≤ (βmin r Δ d α' * s) ^ W.card := pow_nonneg hb0 _
    calc (βmin r Δ d α' * s) ^ W.card * (βmin r Δ d α' * s) *
          (sigma cls G ψ H 𝒴 ((T \ W).erase a) : ℝ)
        = (βmin r Δ d α' * s) ^ W.card *
          (βmin r Δ d α' * s * (sigma cls G ψ H 𝒴 ((T \ W).erase a) : ℝ)) := by ring
      _ ≤ (βmin r Δ d α' * s) ^ W.card * (sigma cls G ψ H 𝒴 (T \ W) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ ≤ sigma cls G ψ H 𝒴 T := ih hW'

/-! ## (c) The real geometric sum -/

/-- Closed form `∑_{y=3}^{n} y² 2^{-y} = 9/2 - (n² + 4n + 6)/2^n` for `n ≥ 2`. -/
private lemma sum_sq_half_pow_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ y ∈ Finset.Icc 3 n, ((y : ℝ) ^ 2 / 2 ^ y) = 9 / 2 - ((n:ℝ)^2 + 4 * n + 6) / 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

/-- `∑_{y=3}^{n} y² 2^{-y} ≤ 9/2`. -/
lemma sum_sq_half_pow (n : ℕ) :
    ∑ y ∈ Finset.Icc 3 n, ((y : ℝ) ^ 2 / 2 ^ y) ≤ 9 / 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega)]; norm_num
  · rw [sum_sq_half_pow_eq n hn]
    have : 0 ≤ ((n:ℝ)^2 + 4 * n + 6) / 2 ^ n := by positivity
    linarith

/-- Key estimate: for `r t ≥ (r-1) y`, `t ≤ y`, `(ε_* (r-1)Δ)^t ≤ (β/2)^y`, from
`ε_*^{(r-1)/r} ≤ β/(2(r-1)Δ)`. -/
lemma eps_D_pow_le {r Δ y t : ℕ} {εs β : ℝ} (hr : 3 ≤ r) (hΔ : 1 ≤ Δ) (hε0 : 0 < εs)
    (hε1 : εs ≤ 1) (hβ0 : 0 < β)
    (hε2 : εs ≤ (β / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (hty : (r - 1) * y ≤ r * t) (hty' : t ≤ y) :
    (εs * (((r - 1) * Δ : ℕ) : ℝ)) ^ t ≤ (β / 2) ^ y := by
  have hr1 : (1:ℝ) ≤ (r:ℝ) - 1 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hD : (((r - 1) * Δ : ℕ) : ℝ) = ((r:ℝ) - 1) * Δ := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [hD]
  set D : ℝ := ((r:ℝ) - 1) * Δ with hDdef
  have hD1 : 1 ≤ D := by
    have : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith
  have hD0 : 0 < D := by linarith
  set a : ℝ := ((r:ℝ) - 1) / r with ha
  have hr0 : (0:ℝ) < r := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hr0.le
  -- εs^a ≤ β/(2D)
  have hb0 : 0 ≤ β / (2 * D) := by positivity
  have h1 : εs ^ a ≤ β / (2 * D) := by
    calc εs ^ a ≤ ((β / (2 * D)) ^ ((r : ℝ) / ((r : ℝ) - 1))) ^ a := by
          apply Real.rpow_le_rpow hε0.le _ ha0
          simpa [hDdef, mul_assoc] using hε2
      _ = β / (2 * D) := by
          rw [← Real.rpow_mul hb0, ha, div_mul_div_comm]
          rw [show (r:ℝ) * ((r:ℝ) - 1) / (((r:ℝ) - 1) * r) = 1 by
            rw [mul_comm]; exact div_self (by positivity)]
          exact Real.rpow_one _
  -- εs^t ≤ (εs^a)^y
  have h2 : εs ^ t ≤ (εs ^ a) ^ y := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    apply Real.rpow_le_rpow_of_exponent_ge hε0 hε1
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ hr0]
    have : (((r - 1) * y : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) := by exact_mod_cast hty
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this
    linarith
  have h3 : D ^ t ≤ D ^ y := pow_le_pow_right₀ hD1 hty'
  rw [mul_pow]
  calc εs ^ t * D ^ t ≤ (εs ^ a) ^ y * D ^ y :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ ≤ (β / (2 * D)) ^ y * D ^ y := by
        gcongr
    _ = (β / 2) ^ y := by
        rw [← mul_pow]; congr 1; field_simp

/-- One term of the union bound is at most `ε_* β s σ' · y 2^{-y}`
(the powers of `s` cancel to a single `s`). -/
lemma ebad_term_le {r Δ m s y κ : ℕ} {εs β σ' Yv : ℝ} (hr : 3 ≤ r) (hΔ : 1 ≤ Δ) (hε0 : 0 < εs)
    (hε1 : εs ≤ 1) (hβ0 : 0 < β) (hβs : 1 ≤ β * s) (hms : (m : ℝ) ≤ s) (hσ : 0 ≤ σ')
    (hε2 : εs ≤ (β / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (_hY0 : 0 ≤ Yv) (hY : Yv ≤ (εs * s) ^ (y + 1 - κ)) (hκ : 1 ≤ κ) (hrκ : r * κ ≤ y) :
    Yv * y * (m : ℝ) ^ (κ - 1) * (((r - 1) * Δ : ℕ) : ℝ) ^ (y - κ) *
        (σ' / (β * s) ^ (y - 1)) ≤ εs * (β * s) * σ' * (y / 2 ^ y) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, y = t + (k + 1) := ⟨y - (k + 1), by
    have : k + 1 ≤ r * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega⟩
  have e1 : t + (k + 1) + 1 - (k + 1) = t + 1 := by omega
  have e2 : k + 1 - 1 = k := by omega
  have e3 : t + (k + 1) - (k + 1) = t := by omega
  have e4 : t + (k + 1) - 1 = t + k := by omega
  rw [e1] at hY
  rw [e2, e3, e4]
  have hty : (r - 1) * (t + (k + 1)) ≤ r * t := by
    rw [Nat.sub_one_mul]
    have h := hrκ
    ring_nf at h ⊢
    omega
  have hE := eps_D_pow_le (y := t + (k + 1)) (t := t) hr hΔ hε0 hε1 hβ0 hε2 hty (by omega)
  set D : ℝ := (((r - 1) * Δ : ℕ) : ℝ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hbs : 0 < β * s := by linarith
  have hcore : Yv * (m:ℝ) ^ k * D ^ t ≤ εs * (s:ℝ) ^ (t + (k + 1)) * (β / 2) ^ (t + (k + 1)) := by
    calc Yv * (m:ℝ) ^ k * D ^ t ≤ (εs * s) ^ (t + 1) * (s:ℝ) ^ k * D ^ t := by
          gcongr
      _ = εs * (s:ℝ) ^ (t + (k + 1)) * (εs * D) ^ t := by ring
      _ ≤ εs * (s:ℝ) ^ (t + (k + 1)) * (β / 2) ^ (t + (k + 1)) := by
          gcongr
  have hyP : 0 ≤ ((t + (k + 1) : ℕ) : ℝ) * (σ' / (β * s) ^ (t + k)) := by positivity
  calc Yv * ((t + (k + 1) : ℕ) : ℝ) * (m:ℝ) ^ k * D ^ t * (σ' / (β * s) ^ (t + k))
      = (Yv * (m:ℝ) ^ k * D ^ t) * (((t + (k + 1) : ℕ) : ℝ) * (σ' / (β * s) ^ (t + k))) := by ring
    _ ≤ (εs * (s:ℝ) ^ (t + (k + 1)) * (β / 2) ^ (t + (k + 1))) *
          (((t + (k + 1) : ℕ) : ℝ) * (σ' / (β * s) ^ (t + k))) :=
        mul_le_mul_of_nonneg_right hcore hyP
    _ = εs * (β * s) * σ' * (((t + (k + 1) : ℕ) : ℝ) / 2 ^ (t + (k + 1))) := by
        have hb : (β * s) ≠ 0 := hbs.ne'
        have hb' : (β * s) ^ (t + k) ≠ 0 := pow_ne_zero _ hb
        rw [div_pow]
        field_simp
        ring

/-- At most `y/r` values `κ ≥ 1` satisfy `rκ ≤ y`. -/
lemma card_kappa_le {r y : ℕ} (hr : 1 ≤ r) :
    (((Finset.Icc 1 y).filter (fun κ => r * κ ≤ y)).card : ℝ) ≤ (y : ℝ) / r := by
  have hsub : (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y) ⊆ Finset.Icc 1 (y / r) := by
    intro κ hκ
    rw [Finset.mem_filter, Finset.mem_Icc] at hκ
    rw [Finset.mem_Icc]
    exact ⟨hκ.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hκ.2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  calc (((Finset.Icc 1 y).filter (fun κ => r * κ ≤ y)).card : ℝ) ≤ ((y / r : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ (y : ℝ) / r := Nat.cast_div_le

/-- **The geometric sum of Step (d).**  With `|𝒴_{y,κ}| ≤ (ε_* s)^{y-κ+1}`, `m ≤ s` and
`M(y-1) = σ'/(β s)^{y-1}`, the union bound of `ebad_count` is at most `(3/2) ε_* β s σ'`. -/
lemma ebad_sum {r Δ m s : ℕ} {εs β σ' : ℝ} (hr : 3 ≤ r) (hΔ : 1 ≤ Δ) (hε0 : 0 < εs)
    (hε1 : εs ≤ 1) (hβ0 : 0 < β) (hβs : 1 ≤ β * s) (hms : (m : ℝ) ≤ s) (hσ : 0 ≤ σ')
    (hε2 : εs ≤ (β / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (Yc : ℕ → ℕ → ℝ) (hY0 : ∀ y κ, 0 ≤ Yc y κ)
    (hY : ∀ y κ, 1 ≤ y → 1 ≤ κ → Yc y κ ≤ (εs * s) ^ (y + 1 - κ)) :
    ∑ y ∈ Finset.Icc 1 m, ∑ κ ∈ (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y),
        Yc y κ * y * (m : ℝ) ^ (κ - 1) * (((r - 1) * Δ : ℕ) : ℝ) ^ (y - κ) *
          (σ' / (β * s) ^ (y - 1)) ≤ 3 / 2 * εs * (β * s) * σ' := by
  set C : ℝ := εs * (β * s) * σ' with hC
  have hC0 : 0 ≤ C := by have : 0 < β * s := by linarith
                         positivity
  have hr0 : (0:ℝ) < r := by
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  calc _ ≤ ∑ y ∈ Finset.Icc 1 m, ∑ κ ∈ (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y),
          C * ((y : ℝ) / 2 ^ y) := by
        apply Finset.sum_le_sum; intro y hy
        apply Finset.sum_le_sum; intro κ hκ
        rw [Finset.mem_filter, Finset.mem_Icc] at hκ
        rw [Finset.mem_Icc] at hy
        exact ebad_term_le hr hΔ hε0 hε1 hβ0 hβs hms hσ hε2 (hY0 y κ) (hY y κ hy.1 hκ.1.1)
          hκ.1.1 hκ.2
    _ = ∑ y ∈ Finset.Icc 1 m, (((Finset.Icc 1 y).filter (fun κ => r * κ ≤ y)).card : ℝ) *
          (C * ((y : ℝ) / 2 ^ y)) := by
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ Finset.Icc 3 m, (((Finset.Icc 1 y).filter (fun κ => r * κ ≤ y)).card : ℝ) *
          (C * ((y : ℝ) / 2 ^ y)) := by
        symm
        apply Finset.sum_subset
        · intro y hy; rw [Finset.mem_Icc] at hy ⊢; omega
        · intro y hy1 hy
          rw [Finset.mem_Icc] at hy hy1
          have : (Finset.Icc 1 y).filter (fun κ => r * κ ≤ y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro κ hκ
            rw [Finset.mem_Icc] at hκ
            have : r ≤ r * κ := Nat.le_mul_of_pos_right _ (by omega)
            omega
          rw [this]; simp
    _ ≤ ∑ y ∈ Finset.Icc 3 m, ((y : ℝ) / r) * (C * ((y : ℝ) / 2 ^ y)) := by
        apply Finset.sum_le_sum; intro y _
        apply mul_le_mul_of_nonneg_right (card_kappa_le (by omega))
        positivity
    _ = C / r * ∑ y ∈ Finset.Icc 3 m, ((y : ℝ) ^ 2 / 2 ^ y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        field_simp
    _ ≤ C / r * (9 / 2) := by
        apply mul_le_mul_of_nonneg_left (sum_sq_half_pow m) (div_nonneg hC0 hr0.le)
    _ ≤ 3 / 2 * C := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
        have : (3:ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
    _ = 3 / 2 * εs * (β * s) * σ' := by rw [hC]; ring

end CubicSize
