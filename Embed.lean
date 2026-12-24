module

public import EmbedCaseB
public import EmbedCaseA
public import EmbedCaseBProof
public import EmbedCaseC
public import EmbedBad

@[expose] public section

/-! # Embed: the `𝒴`-avoiding complex embedding (Proposition 3.1)

Proposition 3.1 of the source proof.  Let `r ≥ 3`, `Δ ≥ 2`, `Δ_cx = Δ 2^r`, `d_r ∈ (0, 1]` and
`α' ∈ (0, 1/(4 Δ_cx^5)]`.  With the hierarchy
`1/s₀ ≪ 1/r_reg, δ ≪ min{δ_r, d_2, …, d_{r-1}} ≤ δ_r ≪ α' ≪ d_r, 1/Δ_cx, 1/r`
(here: `∃ δ_r`, then `∀ d_2, …, d_{r-1}`, `∃ δ, r_reg, s₀`), and with
`c ≤ (α'/8) β_min`, `ε_* ≤ min(α'/6, (β_min/(2(r-1)Δ))^{r/(r-1)})`, every
`(d, δ_r, δ, r_reg)`-regular `(r, r)`-complex `G` with classes of size `s ≥ s₀` and `G_r ≠ ∅`
contains a `𝒴`-avoiding partition-respecting embedding of every `r`-partite `r`-graph `H` with
`v(H) ≤ c s`, `Δ(H) ≤ Δ`, as soon as `|𝒴_{y,κ}| ≤ (ε_* s)^{y-κ+1}`.

Proof structure (helper modules `EmbedCaseB`, `EmbedCaseC`, `EmbedBad`):
* `sigma_step` — inequality (3.1): `σ(U) ≥ (1 - α') · stepFactor U h · σ(U ∖ {h})`, by strong
  induction on `|U|`, with Case (a) (`h` isolated in `(∂H)[U]`), Case (b) (component of `h` of
  order `< Δ_cx^5`, CFKO counting + extension), Case (c) (component of order `≥ Δ_cx^5`, the
  hereditary 3-shell induction with dense counting / dense extension), and Step (d) (subtraction
  of bad `𝒴`-extensions by a BFS count in the 2-section).
* `embed` — telescoping (3.1) over `U = univ` and `emb_of_Phi_univ`.
-/

namespace CubicSize

open Finset

variable {N m r : ℕ}

/-! ## Elementary facts -/

/-- `α' ≤ 1/(4 Δ_cx^5) ≤ 1`. -/
lemma Basic31.α'_le_one {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ}
    (hB : Basic31 cls G ψ H Δ d s α' c) : α' ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
    have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (by have := hB.hΔ; positivity)
    exact_mod_cast this
  have h5 : (1 : ℝ) ≤ 4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 := by
    have := one_le_pow₀ (n := 5) h1
    linarith
  exact hB.hα'1.trans ((div_le_one (by linarith)).mpr h5)

/-- The step factor of (3.1) is nonnegative. -/
lemma stepFactor_nonneg {H : Finset (Finset (Fin m))} {d : ℕ → ℝ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (s : ℕ) (U : Finset (Fin m)) (h : Fin m) :
    0 ≤ stepFactor r d s H U h := by
  unfold stepFactor
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i hi => ?_)
  obtain ⟨h2, hr⟩ := Finset.mem_Icc.mp hi
  exact pow_nonneg (hd i h2 hr).1.le _

/-- `σ(U) = |𝓔_all(U)| - |𝓔_bad(U)|` (one inequality suffices). -/
lemma sigma_ge_Eall_sub_Ebad (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) :
    ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) - ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) ≤
      (sigma cls G ψ H 𝒴 U : ℝ) := by
  have h0 : (Eall cls G ψ H 𝒴 U h).ncard ≤
      (Ebad cls G ψ H 𝒴 U h).ncard + sigma cls G ψ H 𝒴 U :=
    Set.ncard_le_ncard_sdiff_add_ncard _ _ (Set.toFinite _)
  have h1 : ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) ≤
      ((Ebad cls G ψ H 𝒴 U h).ncard : ℝ) + (sigma cls G ψ H 𝒴 U : ℝ) := by
    exact_mod_cast h0
  linarith

/-! ## The induction step for (3.1) -/

/-- **Inequality (3.1)** for `U`, given (3.1) on all strict subsets of `U`: Cases (a), (b),
(c) and Step (d), combined via `σ(U) ≥ |𝓔_all(U)| - |𝓔_bad(U)|` and
`1 - 3α'/8 - α'/4 ≥ 1 - α'`. -/
theorem sigma_step {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c εs : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hext : ExtendsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hextr : ExtendsAt cls G d s (epsR r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hdense : DenseAt cls G d s (epsR1 r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hs0 : s0C r Δ d α' ≤ s)
    (hεs0 : 0 < εs) (hεs1 : εs ≤ α' / 6)
    (hεs2 : εs ≤ (βmin r Δ d α' / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (hY : ComponentBound 𝒴 (εs * s))
    (U : Finset (Fin m)) (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W) :
    Step31 cls G ψ H 𝒴 d s α' U := by
  intro h hh
  by_cases hA : (compOf H U h).card < 2
  · exact caseA_step hB U h hh hA
  have hE : (1 - 3 * α' / 8) * stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) ≤
      ((Eall cls G ψ H 𝒴 U h).ncard : ℝ) := by
    by_cases hb : (compOf H U h).card < (Δ * 2 ^ r) ^ 5
    · exact caseB_Eall_lower hB hcnt hext U h hh (by omega) hb IH
    · exact caseC_Eall_lower hB hcnt hextr hdense hs0 U h hh (by omega) IH
  have hBad := stepD_Ebad_upper hB hεs0 hεs1 hεs2 hY U h hh IH
  have hS := sigma_ge_Eall_sub_Ebad cls G ψ H 𝒴 U h
  have hX : 0 ≤ stepFactor r d s H U h * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) :=
    mul_nonneg (stepFactor_nonneg hB.hd s U h) (Nat.cast_nonneg _)
  have hαX := mul_nonneg hB.hα'.le hX
  nlinarith

/-- (3.1) holds for every `U ⊆ V(H)` (strong induction on `U`). -/
theorem step31_all {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c εs : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hext : ExtendsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    (hextr : ExtendsAt cls G d s (epsR r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hdense : DenseAt cls G d s (epsR1 r Δ d α') ((Δ * 2 ^ r) ^ 5))
    (hs0 : s0C r Δ d α' ≤ s)
    (hεs0 : 0 < εs) (hεs1 : εs ≤ α' / 6)
    (hεs2 : εs ≤ (βmin r Δ d α' / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (hY : ComponentBound 𝒴 (εs * s)) (U : Finset (Fin m)) :
    Step31 cls G ψ H 𝒴 d s α' U :=
  Finset.strongInductionOn U fun U IH =>
    sigma_step hB hcnt hext hextr hdense hs0 hεs0 hεs1 hεs2 hY U IH

/-- Telescoping (3.1) with (3.2): `σ(U) ≥ (β_min s)^{|U|}`. -/
theorem sigma_ge_pow {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hstep : ∀ U, Step31 cls G ψ H 𝒴 d s α' U) (U : Finset (Fin m)) :
    (βmin r Δ d α' * s) ^ U.card ≤ (sigma cls G ψ H 𝒴 U : ℝ) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have hH : ∀ e ∈ H, e.Nonempty := fun e he =>
      Finset.card_pos.mp (by have := (hB.hψ e he).1; have := hB.hr; omega)
    rw [sigma_empty cls G ψ H 𝒴 hH]
    simp
  | insert h U hU ih =>
    have h1 := hstep (insert h U) h (Finset.mem_insert_self h U)
    rw [Finset.erase_insert hU] at h1
    have h2 := step_factor_ge (by have := hB.hr; omega) hB.hψ hB.hdeg hB.hd hB.α'_le_one s (insert h U) h
      (Finset.mem_insert_self h U)
    have hb0 : 0 ≤ βmin r Δ d α' * s := le_trans zero_le_one hB.hs
    rw [Finset.card_insert_of_notMem hU, pow_succ]
    calc (βmin r Δ d α' * s) ^ U.card * (βmin r Δ d α' * s)
        ≤ (sigma cls G ψ H 𝒴 U : ℝ) * ((1 - α') * stepFactor r d s H (insert h U) h) :=
          mul_le_mul ih h2 hb0 (Nat.cast_nonneg _)
      _ = (1 - α') * stepFactor r d s H (insert h U) h * (sigma cls G ψ H 𝒴 U : ℝ) := by ring
      _ ≤ _ := h1

/-! ## Parameter choice

The counting, extension and dense counting/extension lemmas are each applied to finitely many
instances (orders `ℓ ≤ Δ_cx^5`, sizes `ℓ' < ℓ` of the fixed subcomplex, three error levels).
Regularity is monotone in its parameters (smaller `δ_r`, `δ` and larger `r_reg` are stronger),
so taking minima of the `δ`'s and maxima of the `r`'s and `n₀`'s gives uniform parameters. -/

/-- Shrinking `δ` strengthens `(d, δ, r)`-regularity. -/
private lemma ep_reg_mono_delta {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ δ' : ℝ} {r : ℕ} (h : IsRegular cr j G P d δ' r)
    (hδ : δ' ≤ δ) : IsRegular cr j G P d δ r := by
  intro Q hQ hK
  have hU : (0 : ℝ) ≤ ((⋃ i, KClique cr j (Q i)).ncard : ℝ) := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ ((KClique cr j P).ncard : ℝ) := Nat.cast_nonneg _
  have h1 := h Q hQ (le_trans (mul_le_mul_of_nonneg_right hδ hP) hK)
  exact h1.trans (mul_le_mul_of_nonneg_right hδ hU)

/-- Testing more subgraphs at once (larger `r`) strengthens regularity. -/
private lemma ep_reg_mono_r {N : ℕ} {cr : Finset (Fin N) → Prop} {j : ℕ}
    {G P : Set (Finset (Fin N))} {d δ : ℝ} {r r' : ℕ} (h : IsRegular cr j G P d δ r')
    (hr : r ≤ r') : IsRegular cr j G P d δ r := by
  intro Q hQ hK
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  set Q' : Fin r' → Set (Finset (Fin N)) :=
    fun i => if hi : i.val < r then Q ⟨i, hi⟩ else Q ⟨0, hr0⟩ with hQ'
  have hU : (⋃ i, KClique cr j (Q' i)) = ⋃ i, KClique cr j (Q i) := by
    ext S
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h' : i.val < r
      · exact ⟨⟨i, h'⟩, by simpa [hQ', h'] using hi⟩
      · exact ⟨⟨0, hr0⟩, by simpa [hQ', h'] using hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨⟨i, lt_of_lt_of_le i.2 hr⟩, ?_⟩
      simpa [hQ', i.2] using hi
  have hQ'P : ∀ i, Q' i ⊆ P := by
    intro i
    by_cases h' : i.val < r
    · simpa [hQ', h'] using hQ ⟨i, h'⟩
    · simpa [hQ', h'] using hQ ⟨0, hr0⟩
  have := h Q' hQ'P (by rw [hU]; exact hK)
  rwa [hU] at this

/-- Monotonicity of `(d, δ_k, δ, r)`-regular complexes in `(δ_k, δ, r)`. -/
private lemma ep_complex_mono {N k : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {d : ℕ → ℝ} {δk δk' δ δ' : ℝ} {rr rr' : ℕ} (h : IsRegularComplex cls G d δk' δ' rr')
    (hk : δk' ≤ δk) (hδ : δ' ≤ δ) (hr : rr ≤ rr') : IsRegularComplex cls G d δk δ rr :=
  ⟨h.1, fun j hj hjr A hA => ep_reg_mono_delta (h.2.1 j hj hjr A hA) hδ,
    ep_reg_mono_r (ep_reg_mono_delta h.2.2 hk) hr⟩

/-- A `(k, top)`-complex is also a `(k, top')`-complex for `top' ≤ top`. -/
private lemma ep_complex_trunc {V : Type*} {k top top' : ℕ} {cls : V → Fin k}
    {G : ℕ → Set (Finset V)} (h : IsComplex cls top G) (ht : top' ≤ top) :
    IsComplex cls top' G :=
  ⟨fun i h1 h2 => h.1 i h1 (h2.trans ht), h.2.1, fun i h1 h2 => h.2.2 i h1 (h2.trans ht)⟩

/-- A conclusion about a complex `G` with classes of size `s`. -/
private abbrev EPConcl (k : ℕ) : Type :=
  (N : ℕ) → (Fin N → Fin k) → (ℕ → Set (Finset (Fin N))) → ℕ → Prop

/-- `C` holds for every `(d, δ_k, δ, r)`-regular complex with classes of size `s ≥ n₀`. -/
private def EPInst (k : ℕ) (d : ℕ → ℝ) (C : EPConcl k) (δk δ : ℝ) (rr n₀ : ℕ) : Prop :=
  ∀ s, n₀ ≤ s → ∀ (N : ℕ) (cls : Fin N → Fin k) (G : ℕ → Set (Finset (Fin N))),
    ClassesOfSize cls s → IsRegularComplex cls G d δk δ rr → C N cls G s

private lemma EPInst.mono {k : ℕ} {d : ℕ → ℝ} {C : EPConcl k} {δk δk' δ δ' : ℝ}
    {rr rr' n n' : ℕ} (h : EPInst k d C δk δ rr n) (hk : δk' ≤ δk) (hδ : δ' ≤ δ)
    (hr : rr ≤ rr') (hn : n ≤ n') : EPInst k d C δk' δ' rr' n' :=
  fun s hs N cls G hcls hG => h s (hn.trans hs) N cls G hcls (ep_complex_mono hG hk hδ hr)

/-- Two instances combine (minimum of the `δ`'s, maximum of `r` and `n₀`). -/
private lemma ep_and {k : ℕ} {d : ℕ → ℝ} {C₁ C₂ : EPConcl k} {δk : ℝ}
    (h₁ : ∃ δ, 0 < δ ∧ ∃ rr n, EPInst k d C₁ δk δ rr n)
    (h₂ : ∃ δ, 0 < δ ∧ ∃ rr n, EPInst k d C₂ δk δ rr n) :
    ∃ δ, 0 < δ ∧ ∃ rr n, EPInst k d (fun N cls G s => C₁ N cls G s ∧ C₂ N cls G s) δk δ rr n := by
  obtain ⟨δ₁, hδ₁, r₁, n₁, hI₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, r₂, n₂, hI₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max r₁ r₂, max n₁ n₂, fun s hs N cls G hcls hG => ⟨?_, ?_⟩⟩
  · exact (hI₁.mono le_rfl (min_le_left _ _) (le_max_left _ _) (le_max_left _ _))
      s hs N cls G hcls hG
  · exact (hI₂.mono le_rfl (min_le_right _ _) (le_max_right _ _) (le_max_right _ _))
      s hs N cls G hcls hG

/-- Finitely many instances combine. -/
private lemma ep_finset {k : ℕ} {d : ℕ → ℝ} {ι : Type} [DecidableEq ι] {δk : ℝ}
    (T : Finset ι) (C : ι → EPConcl k)
    (h : ∀ i ∈ T, ∃ δ, 0 < δ ∧ ∃ rr n, EPInst k d (C i) δk δ rr n) :
    ∃ δ, 0 < δ ∧ ∃ rr n,
      EPInst k d (fun N cls G s => ∀ i ∈ T, C i N cls G s) δk δ rr n := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, 0, fun _ _ _ _ _ _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, rr, n, hI⟩ := ep_and (h a (Finset.mem_insert_self a T))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨δ, hδ, rr, n, fun s hs N cls G hcls hG i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hI s hs N cls G hcls hG
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1
    · exact h2 i hi

/-- The "choose `δ_k`, then for all `d` choose `δ, r, n₀`" shape of the cited lemmas. -/
private def EPPre (k : ℕ) (dk : ℝ) (C : (ℕ → ℝ) → EPConcl k) (δk : ℝ) : Prop :=
  ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ k → 0 < d i) → d k = dk →
    ∃ δ, 0 < δ ∧ ∃ rr n, EPInst k d (C d) δk δ rr n

private lemma EPPre.mono {k : ℕ} {dk : ℝ} {C : (ℕ → ℝ) → EPConcl k} {δk δk' : ℝ}
    (h : EPPre k dk C δk) (hk : δk' ≤ δk) : EPPre k dk C δk' := by
  intro d hd hdk
  obtain ⟨δ, hδ, rr, n, hI⟩ := h d hd hdk
  exact ⟨δ, hδ, rr, n, hI.mono hk le_rfl le_rfl le_rfl⟩

/-- A common positive `δ_k` for finitely many instances. -/
private lemma ep_pre_finset {k : ℕ} {dk : ℝ} {ι : Type} [DecidableEq ι] (T : Finset ι)
    (C : ι → (ℕ → ℝ) → EPConcl k) (h : ∀ i ∈ T, ∃ δk, 0 < δk ∧ EPPre k dk (C i) δk) :
    ∃ δk, 0 < δk ∧ ∀ i ∈ T, EPPre k dk (C i) δk := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T ha ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := h a (Finset.mem_insert_self a T)
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h₁.mono (min_le_left _ _)
    · exact (h₂ i hi).mono (min_le_right _ _)

/-- The CFKO extension conclusion for complexes on exactly `p.1` vertices and fixed
subcomplexes on `p.2` vertices, with error `β`. -/
private def EPExt (k : ℕ) (β : ℝ) (p : ℕ × ℕ) (d : ℕ → ℝ) : EPConcl k :=
  fun _ cls G s => ∀ (clsW : Fin p.1 → Fin k) (K : ℕ → Set (Finset (Fin p.1))),
    IsComplex clsW k K → ∀ S : Finset (Fin p.1), S.card = p.2 →
    ({f₀ | f₀ ∈ Copies k cls G clsW K S ∧
        ¬ |((Extensions k cls G clsW K S f₀).ncard : ℝ) -
            (s : ℝ) ^ (p.1 - p.2) * ∏ i ∈ Finset.Icc 2 k,
              d i ^ ((K i).ncard - edgesIn K i S)|
          ≤ β * ((s : ℝ) ^ (p.1 - p.2) * ∏ i ∈ Finset.Icc 2 k,
              d i ^ ((K i).ncard - edgesIn K i S))}.ncard : ℝ)
      ≤ β * ((Copies k cls G clsW K S).ncard : ℝ)

/-- Index set of pairs `1 ≤ ℓ' < ℓ ≤ L`. -/
private def epPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter (fun p => 1 ≤ p.2 ∧ p.2 < p.1)

private lemma ep_mem_pairs {L ℓ ℓ' : ℕ} (h1 : 1 ≤ ℓ') (h2 : ℓ' < ℓ) (hL : ℓ ≤ L) :
    (ℓ, ℓ') ∈ epPairs L := by
  simp only [epPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, h1, h2⟩

/-- CFKO extension, for all pairs at once, with a common `δ_k`. -/
private lemma ep_ext_common (hExt : CFKOExtension) {k : ℕ} (hk : 2 ≤ k) (L : ℕ) {β dk : ℝ}
    (hβ : 0 < β) (hdk : 0 < dk) :
    ∃ δk, 0 < δk ∧ ∀ p ∈ epPairs L, EPPre k dk (EPExt k β p) δk := by
  refine ep_pre_finset (epPairs L) (fun p => EPExt k β p) fun p hp => ?_
  simp only [epPairs, Finset.mem_filter] at hp
  exact hExt k hk p.1 p.2 hp.2.1 hp.2.2 β dk hβ hdk

/-- From the per-pair extension conclusions to `ExtendsAt`. -/
private lemma ep_extendsAt {N k L : ℕ} {cls : Fin N → Fin k} {G : ℕ → Set (Finset (Fin N))}
    {d : ℕ → ℝ} {s : ℕ} {β : ℝ} (h : ∀ p ∈ epPairs L, EPExt k β p d N cls G s) :
    ExtendsAt cls G d s β L := by
  intro ℓ clsW K hℓ hK S h1 h2
  exact h (ℓ, S.card) (ep_mem_pairs h1 h2 hℓ) clsW K hK S rfl

/-- `α' < 1`. -/
private lemma ep_α'_lt_one {r Δ : ℕ} (hΔ : 2 ≤ Δ) {α' : ℝ} (hα' : 0 < α')
    (hα'1 : α' ≤ 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5)) : α' < 1 := by
  have h1 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) := by
    have : 1 ≤ Δ * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h5 : (1 : ℝ) ≤ ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 := one_le_pow₀ h1
  have hpos : (0 : ℝ) < 4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5 := by positivity
  have h2 : α' * (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5) ≤ 1 := (le_div_iff₀ hpos).mp hα'1
  nlinarith


/-- Parameter choice for Proposition 3.1 from the counting, extension and dense
counting/extension lemmas, applied to the finitely many orders `ℓ ≤ Δ_cx^5` with errors
`α'/16`, `ε_r`, `ε_{r-1}` (taking `δ_r` the minimum, and `δ`, `r_reg`, `s₀` the min/max of the
finitely many instantiations; additionally `s₀ ≥ 1/β_min` and `s₀ ≥ s0C`). -/
lemma embed_params (hCount : RodlSchachtCounting) (hExt : CFKOExtension)
    (hDense : KRSDenseCountingExtension) (r Δ : ℕ) (hr : 3 ≤ r) (hΔ : 2 ≤ Δ) (dr α' : ℝ)
    (hdr : 0 < dr) (hdr1 : dr ≤ 1) (hα' : 0 < α')
    (hα'1 : α' ≤ 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5)) :
    ∃ δr : ℝ, 0 < δr ∧ ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i ∧ d i ≤ 1) → d r = dr →
    ∃ δ : ℝ, 0 < δ ∧ ∃ rreg s₀ : ℕ, 1 ≤ rreg ∧ ∀ s : ℕ, s₀ ≤ s →
      1 ≤ βmin r Δ d α' * s ∧ s0C r Δ d α' ≤ s ∧
      ∀ (N : ℕ) (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))), ClassesOfSize cls s →
        IsRegularComplex cls G d δr δ rreg →
        CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5) ∧
        ExtendsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5) ∧
        ExtendsAt cls G d s (epsR r Δ d α') ((Δ * 2 ^ r) ^ 5) ∧
        DenseAt cls G d s (epsR1 r Δ d α') ((Δ * 2 ^ r) ^ 5) := by
  classical
  set L := (Δ * 2 ^ r) ^ 5 with hLdef
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr2 : 2 ≤ r := by omega
  set β₂ : ℝ := min ((α' / 12) ^ 2) (dr ^ (2 * (Δ * 2 ^ r) ^ 3) / 100) with hβ₂
  have hβ₁ : 0 < α' / 16 := by positivity
  have hβ₂pos : 0 < β₂ := lt_min (by positivity) (by positivity)
  -- `δ_r`: before `d`, from the counting lemma and the two extension instances.
  obtain ⟨δ₀, hδ₀, hRS⟩ : ∃ δk, 0 < δk ∧
      EPPre r dr (fun d _ cls G s => CountsAt cls G d s (α' / 16) L) δk :=
    hCount r hr2 L hL (α' / 16) dr hβ₁ hdr
  obtain ⟨δ₁, hδ₁, hC₁⟩ := ep_ext_common hExt hr2 L hβ₁ hdr
  obtain ⟨δ₂, hδ₂, hC₂⟩ := ep_ext_common hExt hr2 L hβ₂pos hdr
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun d hd hdr' => ?_⟩
  have hdpos : ∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i := fun i h1 h2 => (hd i h1 h2).1
  have hdall : ∀ i ∈ Finset.Icc 2 r, 0 < d i := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rcases Nat.lt_or_ge i r with hlt | hge
    · exact hdpos i h1 hlt
    · rw [le_antisymm h2 hge, hdr']; exact hdr
  have hepsR : epsR r Δ d α' = β₂ := by unfold epsR; rw [hdr']
  have hepsR1 : 0 < epsR1 r Δ d α' := by
    unfold epsR1
    rw [hepsR]
    have := Finset.prod_pos hdall
    positivity
  -- `δ, r_reg, s₀`: after `d`.
  have I₀ := (hRS.mono (min_le_left δ₀ (min δ₁ δ₂))) d hdpos hdr'
  have I₁ := ep_finset (epPairs L) _ fun p hp =>
    ((hC₁ p hp).mono ((min_le_right δ₀ (min δ₁ δ₂)).trans (min_le_left δ₁ δ₂))) d hdpos hdr'
  have I₂ := ep_finset (epPairs L) _ fun p hp =>
    ((hC₂ p hp).mono ((min_le_right δ₀ (min δ₁ δ₂)).trans (min_le_right δ₁ δ₂))) d hdpos hdr'
  have I₃ : ∃ δ, 0 < δ ∧ ∃ rr n, EPInst r d
      (fun _ cls G s => DenseAt cls G d s (epsR1 r Δ d α') L) (min δ₀ (min δ₁ δ₂)) δ rr n := by
    obtain ⟨δ, hδ, n, h⟩ := hDense r hr L hL _ hepsR1 d hdpos
    exact ⟨δ, hδ, 0, n, fun s hs N cls G hcls hG =>
      h s hs N cls G hcls (ep_complex_trunc hG.1 (Nat.sub_le _ _)) hG.2.1⟩
  obtain ⟨δ, hδ, rr, n, hI⟩ := ep_and (ep_and (ep_and I₀ I₁) I₂) I₃
  have hβmin : 0 < βmin r Δ d α' := by
    unfold βmin
    have h1 : 0 < 1 - α' := by linarith [ep_α'_lt_one hΔ hα' hα'1]
    have h2 : 0 < ∏ i ∈ Finset.Ico 2 r, d i ^ (Δ * (r - 1).choose (i - 1)) :=
      Finset.prod_pos fun i hi =>
        pow_pos (hdpos i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2) _
    rw [hdr']
    positivity
  refine ⟨δ, hδ, max rr 1, max n (max ⌈1 / βmin r Δ d α'⌉₊ ⌈s0C r Δ d α'⌉₊),
    le_max_right _ _, fun s hs => ?_⟩
  have hsn : n ≤ s := (le_max_left _ _).trans hs
  have hsA : ⌈1 / βmin r Δ d α'⌉₊ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsB : ⌈s0C r Δ d α'⌉₊ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  refine ⟨?_, ?_, fun N cls G hcls hG => ?_⟩
  · have h1 : 1 / βmin r Δ d α' ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hsA)
    exact (div_le_iff₀' hβmin).mp h1
  · exact (Nat.le_ceil _).trans (by exact_mod_cast hsB)
  · obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ :=
      hI s hsn N cls G hcls (ep_complex_mono hG le_rfl le_rfl (le_max_left _ _))
    refine ⟨h0, ep_extendsAt h1, ?_, h3⟩
    rw [hepsR]
    exact ep_extendsAt h2

/-! ## Proposition 3.1 -/

/-- **Proposition 3.1** (`r`-partite `𝒴`-avoiding complex embedding). -/
theorem embed (hCount : RodlSchachtCounting) (hExt : CFKOExtension)
    (hDense : KRSDenseCountingExtension) (r Δ : ℕ) (hr : 3 ≤ r) (hΔ : 2 ≤ Δ) (dr α' : ℝ)
    (hdr : 0 < dr) (hdr1 : dr ≤ 1) (hα' : 0 < α')
    (hα'1 : α' ≤ 1 / (4 * ((Δ * 2 ^ r : ℕ) : ℝ) ^ 5)) :
    ∃ δr : ℝ, 0 < δr ∧ ∀ d : ℕ → ℝ, (∀ i, 2 ≤ i → i + 1 ≤ r → 0 < d i ∧ d i ≤ 1) → d r = dr →
    ∃ δ : ℝ, 0 < δ ∧ ∃ rreg s₀ : ℕ, 1 ≤ rreg ∧
    ∀ c εs : ℝ, 0 < c → c ≤ α' / 8 * βmin r Δ d α' → 0 < εs → εs ≤ α' / 6 →
      εs ≤ (βmin r Δ d α' / (2 * ((r : ℝ) - 1) * Δ)) ^ ((r : ℝ) / ((r : ℝ) - 1)) →
    ∀ s : ℕ, s₀ ≤ s →
    ∀ (N : ℕ) (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N))), ClassesOfSize cls s →
      IsRegularComplex cls G d δr δ rreg → (G r).Nonempty →
    ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (ψ : Fin m → Fin r), IsPartite ψ H → HDegLE Δ H →
      (m : ℝ) ≤ c * s →
    ∀ 𝒴 : Finset (Finset (Finset (Fin N))), ComponentBound 𝒴 (εs * s) →
    ∃ φ : Fin m → Fin N, Function.Injective φ ∧ (∀ x, cls (φ x) = ψ x) ∧
      (∀ e ∈ H, e.image φ ∈ G r) ∧ Avoids 𝒴 φ H := by
  obtain ⟨δr, hδr, hrest⟩ := embed_params hCount hExt hDense r Δ hr hΔ dr α' hdr hdr1 hα' hα'1
  refine ⟨δr, hδr, fun d hd hdr' => ?_⟩
  obtain ⟨δ, hδ, rreg, s₀, hrreg, hs⟩ := hrest d hd hdr'
  refine ⟨δ, hδ, rreg, s₀, hrreg, ?_⟩
  intro c εs hc0 hc hεs0 hεs1 hεs2 s hs₀ N cls G hcls hreg hGr m H ψ hψ hdeg hm 𝒴 hY
  obtain ⟨hs1, hs0C, hlem⟩ := hs s hs₀
  obtain ⟨hcnt, hext, hextr, hdense⟩ := hlem N cls G hcls hreg
  have hd' : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1 := by
    intro i hi hir
    rcases Nat.lt_or_ge i r with hlt | hge
    · exact hd i hi hlt
    · have : i = r := le_antisymm hir hge
      subst this
      rw [hdr']
      exact ⟨hdr, hdr1⟩
  have hB : Basic31 cls G ψ H Δ d s α' c :=
    { hr := hr, hΔ := hΔ, hd := hd', hα' := hα', hα'1 := hα'1, hc0 := hc0, hc := hc,
      hs := hs1, hcls := hcls, hG := hreg.1, hGr := hGr, hψ := hψ, hdeg := hdeg, hm := hm }
  have hstep := step31_all (𝒴 := 𝒴) hB hcnt hext hextr hdense hs0C hεs0 hεs1 hεs2 hY
  have hσ := sigma_ge_pow hB hstep Finset.univ
  have hpow : (1 : ℝ) ≤ (βmin r Δ d α' * s) ^ (Finset.univ : Finset (Fin m)).card :=
    one_le_pow₀ hs1
  have hne : (Phi cls G ψ H 𝒴 Finset.univ).ncard ≠ 0 := by
    intro h0
    have : (sigma cls G ψ H 𝒴 Finset.univ : ℝ) = 0 := by
      unfold sigma; exact_mod_cast h0
    linarith
  obtain ⟨f, hf⟩ := Set.nonempty_of_ncard_ne_zero hne
  exact emb_of_Phi_univ cls G ψ H 𝒴 (by omega) hψ hf

end CubicSize
