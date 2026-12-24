module

public import Embed
public import Regularize

@[expose] public section

/-! # Supersat: `𝒴`-avoiding embeddings into dense `r`-graphs (Theorem 3.2)

Theorem 3.2 of the source proof.  For `r ≥ 3`, `Δ ≥ 2`, `α ∈ (0, 1)` there is `C₁ ≥ 2` such that
for `N ≥ C₁ n`, every `r`-graph `X` on `Fin N` with `e(X) > α C(N, r)`, every `r`-partite
`r`-graph `H` on `Fin m` (`m ≤ n`) with `Δ(H) ≤ Δ`, and every `𝒴` with
`|𝒴_{y,κ}| ≤ n^{y-κ+1}`, there is a `𝒴`-avoiding embedding `H → X`.

Proof: Step 1 (parameters: `d_r = α/8` (the integrality `1/d_r ∈ ℕ` is used only inside the
slicing step, which is encapsulated in `regularize`), `α' = 1/(4Δ_cx^5)`, `δ_r` from `embed`,
`δ_r^reg = min(δ_r, d_r/2)` (regularity is monotone in the error, so `δ_r^reg`-regularity gives
`δ_r`-regularity), the choice functions `δ(·), r_reg(·), s₀(·)` from `embed`,
`T₀, M₀` from `regularize`, `β*_min` with `d_i = 1/T₀`, `c = α' β*_min / 8`, `ε_*`, and `C₁`),
Step 2 (`regularize` gives the regular complex on `Fin (r s)` with `ι` into `X`), then `embed` on
the pulled-back family `𝒴' = {Y' | Y'.image (image ι) ∈ 𝒴}` (`ComponentBound` is preserved by
injective relabelling and `n ≤ ε_* s`), and push the embedding forward along `ι`.
-/

namespace CubicSize

open Finset

section Relabel

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma mem_biUnion_image {g : α → β} (Y : Finset (Finset α)) (z : β) :
    z ∈ (Y.image (Finset.image g)).biUnion id ↔ ∃ x ∈ Y.biUnion id, g x = z := by
  simp only [mem_biUnion, mem_image, id]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hz⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact ⟨x, ⟨e, he, hx⟩, rfl⟩
  · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, mem_image_of_mem g hx⟩

/-- Injective relabelling `g` of the vertex set induces an isomorphism of 2-sections. -/
private noncomputable def twoSectionIso {g : α → β} (hg : Function.Injective g)
    (Y : Finset (Finset α)) : twoSection Y ≃g twoSection (Y.image (Finset.image g)) where
  toEquiv := Equiv.ofBijective
    (fun u => ⟨g u.1, (mem_biUnion_image Y _).2 ⟨u.1, u.2, rfl⟩⟩)
    ⟨fun u v h => Subtype.ext (hg (congrArg Subtype.val h)), fun z => by
      obtain ⟨x, hx, hxz⟩ := (mem_biUnion_image Y z.1).1 z.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩
  map_rel_iff' := by
    intro u v
    change (twoSection _).Adj ⟨g u.1, _⟩ ⟨g v.1, _⟩ ↔ (twoSection Y).Adj u v
    simp only [twoSection, SimpleGraph.fromRel_adj, ne_eq, Subtype.mk.injEq, mem_image]
    have key : ∀ a b : Y.biUnion id, (∃ f, (∃ e ∈ Y, e.image g = f) ∧ g a.1 ∈ f ∧ g b.1 ∈ f) ↔
        ∃ e ∈ Y, a.1 ∈ e ∧ b.1 ∈ e := by
      intro a b
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, ha, hb⟩
        exact ⟨e, he, hg.mem_finset_image.1 ha, hg.mem_finset_image.1 hb⟩
      · rintro ⟨e, he, ha, hb⟩
        exact ⟨_, ⟨e, he, rfl⟩, mem_image_of_mem g ha, mem_image_of_mem g hb⟩
    rw [key u v, key v u, hg.eq_iff, Subtype.val_inj]

/-- The number of components of `2(G_Y)` is invariant under injective relabelling. -/
lemma numComp_image {g : α → β} (hg : Function.Injective g) (Y : Finset (Finset α)) :
    numComp (Y.image (Finset.image g)) = numComp Y :=
  (Nat.card_congr (twoSectionIso hg Y).connectedComponentEquiv).symm

/-- The vertex count `|⋃ Y|` is invariant under injective relabelling. -/
lemma card_biUnion_image {g : α → β} (hg : Function.Injective g) (Y : Finset (Finset α)) :
    ((Y.image (Finset.image g)).biUnion id).card = (Y.biUnion id).card := by
  have : (Y.image (Finset.image g)).biUnion id = (Y.biUnion id).image g := by
    ext z; rw [mem_biUnion_image, mem_image]
  rw [this, card_image_of_injective _ hg]

/-- Pullback of `ComponentBound` along an injective relabelling. -/
lemma ComponentBound.pullback {g : α → β} (hg : Function.Injective g)
    {𝒴 : Finset (Finset (Finset β))} {𝒴' : Finset (Finset (Finset α))}
    (h𝒴' : ∀ Y' ∈ 𝒴', Y'.image (Finset.image g) ∈ 𝒴) {b : ℝ} (h : ComponentBound 𝒴 b) :
    ComponentBound 𝒴' b := by
  intro y κ hy hκ
  refine le_trans ?_ (h y κ hy hκ)
  classical
  have hinj := Finset.image_injective (Finset.image_injective hg)
  unfold compClass
  exact_mod_cast Finset.card_le_card_of_injOn
    (fun Y' : Finset (Finset α) => Y'.image (Finset.image g))
    (fun Y' hY' => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hY' ⊢
      obtain ⟨hmem, hne, hcard, hcomp⟩ := hY'
      exact ⟨h𝒴' _ hmem, hne.image _, by rw [card_biUnion_image hg]; exact hcard,
        by rw [numComp_image hg]; exact hcomp⟩)
    (fun a _ b _ hab => hinj hab)

end Relabel

/-! ## Regularity is monotone in the error parameter -/

/-- `(d, δ, r)`-regularity implies `(d, δ', r)`-regularity for `δ ≤ δ'`. -/
private lemma IsRegular.mono_delta {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ δ' : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ r)
    (hδ : δ ≤ δ') : IsRegular cr j G P d δ' r := by
  intro Q hQ hK
  have h0 : (0 : ℝ) ≤ ((KClique cr j P).ncard : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((⋃ i, KClique cr j (Q i)).ncard : ℝ) := Nat.cast_nonneg _
  exact (h Q hQ (le_trans (mul_le_mul_of_nonneg_right hδ h0) hK)).trans
    (mul_le_mul_of_nonneg_right hδ h1)

/-- A `(d, δ_k, δ, r)`-regular complex is `(d, δ_k', δ, r)`-regular for `δ_k ≤ δ_k'`. -/
private lemma IsRegularComplex.mono_delta {N k : ℕ} {cls : Fin N → Fin k}
    {G : ℕ → Set (Finset (Fin N))} {d : ℕ → ℝ} {δk δk' δ : ℝ} {r : ℕ}
    (h : IsRegularComplex cls G d δk δ r) (hδ : δk ≤ δk') : IsRegularComplex cls G d δk' δ r :=
  ⟨h.1, h.2.1, h.2.2.mono_delta hδ⟩

/-! ## The choice functions `δ(·), r_reg(·), s₀(·)` of Proposition 3.1 -/

/-- Turn the `∀ d ∃ δ r_reg s₀` hierarchy of Proposition 3.1 into choice functions (junk values
outside the admissible density vectors). -/
private lemma choice3 {P : (ℕ → ℝ) → Prop} {R : (ℕ → ℝ) → ℝ → ℕ → ℕ → Prop}
    (h : ∀ d, P d → ∃ δ : ℝ, 0 < δ ∧ ∃ rreg s₀ : ℕ, 1 ≤ rreg ∧ R d δ rreg s₀) :
    ∃ (δf : (ℕ → ℝ) → ℝ) (rf sf : (ℕ → ℝ) → ℕ), (∀ d, 0 < δf d) ∧ (∀ d, 1 ≤ rf d) ∧
      ∀ d, P d → R d (δf d) (rf d) (sf d) := by
  classical
  have : ∀ d, ∃ δ : ℝ, 0 < δ ∧ ∃ rreg s₀ : ℕ, 1 ≤ rreg ∧ (P d → R d δ rreg s₀) := by
    intro d
    by_cases hd : P d
    · obtain ⟨δ, hδ, rreg, s₀, hr, hR⟩ := h d hd
      exact ⟨δ, hδ, rreg, s₀, hr, fun _ => hR⟩
    · exact ⟨1, one_pos, 1, 0, le_rfl, fun h' => absurd h' hd⟩
  choose δf hδf rf sf hrf hR using this
  exact ⟨δf, rf, sf, hδf, hrf, hR⟩

/-! ## Theorem 3.2 -/

/-- **Theorem 3.2** (`r`-partite `𝒴`-avoiding supersaturation). -/
theorem supersat (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) (r Δ : ℕ) (hr : 3 ≤ r)
    (hΔ : 2 ≤ Δ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₁ : ℕ, 2 ≤ C₁ ∧ ∀ n N : ℕ, C₁ * n ≤ N →
      ∀ X : Finset (Finset (Fin N)), IsUnif r X → α * (N.choose r : ℝ) < X.card →
      ∀ m : ℕ, m ≤ n → ∀ (H : Finset (Finset (Fin m))) (ψ : Fin m → Fin r), IsPartite ψ H →
        HDegLE Δ H →
      ∀ 𝒴 : Finset (Finset (Finset (Fin N))), ComponentBound 𝒴 n →
      ∃ φ : Fin m → Fin N, IsEmb H X φ ∧ Avoids 𝒴 φ H := by
  classical
  /- Step 1: parameters. `α' = 1/(4 Δ_cx^5)`, `d_r = α/8`. -/
  have hΔcx1 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  set α' : ℝ := 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5) with hα'def
  have hα'pos : 0 < α' := by positivity
  have hα'lt : α' < 1 := by
    rw [hα'def, div_lt_one (by positivity)]
    nlinarith [one_le_pow₀ hΔcx1 (n := 5)]
  have h1α' : 0 < 1 - α' := by linarith
  set dr : ℝ := α / 8 with hdrdef
  have hdr : 0 < dr := by positivity
  have hdr1 : dr ≤ 1 := by rw [hdrdef]; linarith
  -- `δ_r` and the choice functions `δ(·), r_reg(·), s₀(·)` from Proposition 3.1
  obtain ⟨δr, hδr, hemb⟩ := embed hCount hExt hDense r Δ hr hΔ dr α' hdr hdr1 hα'pos le_rfl
  obtain ⟨δf, rf, sf, hδf, hrf, hR⟩ :=
    choice3 (P := fun d => (∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i ∧ d i ≤ 1) ∧ d r = dr)
      (fun d hd => hemb d hd.1 hd.2)
  -- `T₀, M₀` from the regularity cleaning, with `δ_r^reg = min(δ_r, d_r/2)`
  obtain ⟨T₀, M₀, hT₀, hregz⟩ := regularize hReg hDense r hr α hα hα1 dr hdr le_rfl
    (min δr (dr / 2)) (lt_min hδr (by positivity)) (min_le_right _ _) δf rf sf hδf hrf
  have hT₀pos : (0 : ℝ) < T₀ := by exact_mod_cast hT₀
  -- `β*_min` (all lower densities replaced by their lower bound `1/T₀`)
  set βs : ℝ := (1 - α') * dr ^ Δ *
    ∏ i ∈ Finset.Ico 2 r, (1 / (T₀ : ℝ)) ^ (Δ * (r - 1).choose (i - 1)) with hβsdef
  have hβs : 0 < βs := by positivity
  have hβle : ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ r → 1 / (T₀ : ℝ) ≤ d i ∧ d i ≤ 1) →
      d r = dr → βs ≤ βmin r Δ d α' := by
    intro d hd hdr'
    rw [hβsdef]
    unfold βmin
    rw [hdr']
    gcongr with i hi
    rw [Finset.mem_Ico] at hi
    exact (hd i hi.1 (by omega)).1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  -- `c = α' β*_min / 8` and `ε_* = min(α'/6, (β*_min/(2(r-1)Δ))^{r/(r-1)})`
  set c : ℝ := α' / 8 * βs with hcdef
  set εs : ℝ := min (α' / 6) ((βs / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    with hεsdef
  have hc : 0 < c := by positivity
  have hεs : 0 < εs := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  set μ : ℝ := min c εs with hμdef
  have hμ : 0 < μ := lt_min hc hεs
  /- `C₁ = max(2, M₀, ⌈2 T₀ / min(c, ε_*)⌉)`. -/
  refine ⟨max 2 (max M₀ ⌈2 * (T₀ : ℝ) / μ⌉₊), le_max_left _ _, ?_⟩
  intro n N hN X hX hXd m hm H ψ hH hdeg 𝒴 h𝒴
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `H` is empty and the empty map works.
    obtain rfl : m = 0 := by omega
    have hH0 : H = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have h1 := (hH e he).1
      rw [Finset.eq_empty_of_isEmpty e, Finset.card_empty] at h1
      omega
    subst hH0
    refine ⟨Fin.elim0, ⟨fun a => a.elim0, fun e he => absurd he (Finset.notMem_empty _)⟩, ?_⟩
    intro Y _ hne hsub
    obtain ⟨y, hy⟩ := hne
    have := hsub hy
    simp [edgeImg] at this
  /- Step 2: the regular complex on `Fin (r s)` and its injection `ι` into `X`. -/
  have hC1 : max 2 (max M₀ ⌈2 * (T₀ : ℝ) / μ⌉₊) ≤ N :=
    le_trans (Nat.le_mul_of_pos_right _ hn) hN
  have hM₀ : M₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC1
  obtain ⟨d, hd, hdr', s, cls, G, ι, hs₀, hNs, hι, hcls, hreg, hne, hGX⟩ :=
    hregz N hM₀ X hX hXd
  have hd' : ∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i ∧ d i ≤ 1 := fun i h1 h2 =>
    ⟨lt_of_lt_of_le (by positivity) (hd i h1 h2).1, (hd i h1 h2).2⟩
  have hβ := hβle d hd hdr'
  -- `n ≤ min(c, ε_*) s`
  have hns : (n : ℝ) ≤ μ * s := by
    have h1 : ((⌈2 * (T₀ : ℝ) / μ⌉₊ : ℕ) : ℝ) * n ≤ N := by
      have : ⌈2 * (T₀ : ℝ) / μ⌉₊ * n ≤ N :=
        le_trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right _ _))) hN
      exact_mod_cast this
    have h2 : (N : ℝ) ≤ 2 * T₀ * s := by exact_mod_cast hNs
    have h3 : 2 * (T₀ : ℝ) / μ * n ≤ 2 * T₀ * s :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)) (h1.trans h2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ] at h3
    have h4 : 2 * (T₀ : ℝ) * n ≤ 2 * T₀ * (μ * s) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  -- the pulled-back forbidden family `𝒴' = {Y' | Y'.image (image ι) ∈ 𝒴}`
  set 𝒴' : Finset (Finset (Finset (Fin (r * s)))) :=
    Finset.univ.filter (fun Y' => Y'.image (Finset.image ι) ∈ 𝒴) with h𝒴'def
  have hcb : ComponentBound 𝒴' (εs * s) :=
    (ComponentBound.pullback hι (fun Y' hY' => (Finset.mem_filter.1 hY').2) h𝒴).mono
      (Nat.cast_nonneg _)
      (hns.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hmc : (m : ℝ) ≤ c * s :=
    (Nat.cast_le.2 hm).trans
      (hns.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  -- Proposition 3.1 on the regular complex
  obtain ⟨φ, hφinj, -, hφG, hφav⟩ := hR d ⟨hd', hdr'⟩ c εs hc
    (mul_le_mul_of_nonneg_left hβ (by positivity)) hεs (min_le_left _ _)
    (le_trans (min_le_right _ _) (by gcongr)) s hs₀ (r * s) cls G hcls
    (hreg.mono_delta (min_le_left _ _)) hne m H ψ hH hdeg hmc 𝒴' hcb
  /- Push the embedding forward along `ι`. -/
  refine ⟨ι ∘ φ, ⟨hι.comp hφinj, fun e he => ?_⟩, ?_⟩
  · rw [← Finset.image_image]
    exact hGX _ (hφG e he)
  · intro Y hY hYne hsub
    set Y' : Finset (Finset (Fin (r * s))) :=
      (edgeImg φ H).filter (fun f => f.image ι ∈ Y) with hY'def
    have hYY : Y'.image (Finset.image ι) = Y := by
      ext z
      simp only [hY'def, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨f, ⟨-, hf⟩, rfl⟩
        exact hf
      · intro hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hsub hz)
        refine ⟨e.image φ, ⟨Finset.mem_image_of_mem _ he, ?_⟩, ?_⟩
        · rwa [Finset.image_image]
        · exact Finset.image_image
    refine hφav Y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hYY ▸ hY⟩) ?_
      (Finset.filter_subset _ _)
    rw [← hYY] at hYne
    exact Finset.image_nonempty.1 hYne

end CubicSize
