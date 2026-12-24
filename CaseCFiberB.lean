module

public import CaseCFiberA

@[expose] public section

/-! # CaseCFiberB: the fibre bound for copies in `𝒰`

Section 3.2 of the source proof, Case (c): for `N_h ∈ 𝒰`,
`|N_h →_𝒴 J_h| · |𝒩_h|_G ≤ 10 / d_r^{Δ_cx^3} · σ(U')`.
Split the sum of `fiberN_le_sum` into useful partners (`|N_h ∪ N_h^* → ℱ| ≤
|N_h ∪ N_h^* → ℱ|^{(r-1)} ≤ (1 + ε_{r-1}) / d_r^{Δ_cx^3}` times the level-`r` target, using
(E2), (E4); `∑ |N_h^* →_𝒴 J_h^*| ≤ σ(V(J_h^*))`; telescoping from `V(J_h^*)` to `U'` with
(E3)) and non-useful partners (`|N_h ∪ N_h^* → ℱ| ≤ s^{|ℱ| - |P|}`,
`|N_h^* →_𝒴 J_h^*| ≤ σ(V(J_h'))`, at most `2 ε_{r-1}^{1/4} |𝒩_h^*|_G` of them, telescoping
from `V(J_h')` to `U'` with (E5), (E7), and `ε_{r-1}^{1/4} = √ε_r/4 · (∏ d_i)^{2Δ_cx^4+Δ_cx^2}`).
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}


/-! ## Pure real and product inequalities -/

private lemma prod_Icc_top {r : ℕ} (hr : 3 ≤ r) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Icc 2 r, f i = (∏ i ∈ Finset.Icc 2 (r - 1), f i) * f r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Finset.prod_Icc_succ_top (by omega)]
  simp

private lemma prod_pow_nonneg {r : ℕ} {d : ℕ → ℝ} (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1)
    (t : ℕ) (a : ℕ → ℕ) (ht : t ≤ r) : 0 ≤ ∏ i ∈ Finset.Icc 2 t, d i ^ a i :=
  Finset.prod_nonneg fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact pow_nonneg (hd i h1 (h2.trans ht)).1.le _

/-- Exponent bookkeeping for the useful partners. -/
private lemma prod_useful_le {r : ℕ} (hr : 3 ≤ r) {d : ℕ → ℝ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (a b c : ℕ → ℕ) (M : ℕ)
    (habc : ∀ i, 2 ≤ i → i ≤ r - 1 → a i + b i = c i) (hM : c r ≤ b r + M) :
    (∏ i ∈ Finset.Icc 2 (r - 1), d i ^ a i) * (∏ i ∈ Finset.Icc 2 r, d i ^ b i) * d r ^ M ≤
      ∏ i ∈ Finset.Icc 2 r, d i ^ c i := by
  rw [prod_Icc_top hr (fun i => d i ^ b i), prod_Icc_top hr (fun i => d i ^ c i)]
  have hP : ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ c i =
      (∏ i ∈ Finset.Icc 2 (r - 1), d i ^ a i) * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ b i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [← pow_add, habc i h1 h2]
  rw [hP]
  have hdr := hd r (by omega) le_rfl
  have hle : d r ^ b r * d r ^ M ≤ d r ^ c r := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hdr.1.le hdr.2 hM
  have hnn : 0 ≤ (∏ i ∈ Finset.Icc 2 (r - 1), d i ^ a i) *
      ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ b i :=
    mul_nonneg (prod_pow_nonneg hd _ a (by omega)) (prod_pow_nonneg hd _ b (by omega))
  calc (∏ i ∈ Finset.Icc 2 (r - 1), d i ^ a i) *
        ((∏ i ∈ Finset.Icc 2 (r - 1), d i ^ b i) * d r ^ b r) * d r ^ M
      = ((∏ i ∈ Finset.Icc 2 (r - 1), d i ^ a i) * ∏ i ∈ Finset.Icc 2 (r - 1), d i ^ b i) *
          (d r ^ b r * d r ^ M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hnn

/-- Exponent bookkeeping for the non-useful partners. -/
private lemma prod_bad_le {r : ℕ} {d : ℕ → ℝ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (b c : ℕ → ℕ) (M : ℕ)
    (hbc : ∀ i, 2 ≤ i → i ≤ r → c i ≤ b i + M) :
    (∏ i ∈ Finset.Icc 2 r, d i ^ b i) * (∏ i ∈ Finset.Icc 2 r, d i) ^ M ≤
      ∏ i ∈ Finset.Icc 2 r, d i ^ c i := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact mul_nonneg (pow_nonneg (hd i h1 h2).1.le _) (pow_nonneg (hd i h1 h2).1.le _)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [← pow_add]
    exact pow_le_pow_of_le_one (hd i h1 h2).1.le (hd i h1 h2).2 (hbc i h1 h2)

/-- Bernoulli: `(1 - α')^k ≥ 1/2` once `k α' ≤ 1/2`. -/
private lemma pow_one_sub_ge {α' D : ℝ} {k : ℕ} (hα : 0 < α') (hD : 1 ≤ D)
    (hα1 : α' ≤ 1 / (4 * D)) (hk : (k : ℝ) ≤ 2 * D) : 1 / 2 ≤ (1 - α') ^ k := by
  have h4 : α' * (4 * D) ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at hα1; exact hα1
  have hα2 : α' ≤ 1 / 4 := by nlinarith
  have hb := one_add_mul_le_pow (a := -α') (by linarith) k
  have hkα : (k : ℝ) * α' ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hk hα.le]
  rw [sub_eq_add_neg]
  nlinarith

/-- `ε_{r-1}^{1/4} ≤ (∏ d_i)^{2Δ_cx^4} / 40`. -/
private lemma sqrt_sqrt_le {εr εr1 D : ℝ} {A B : ℕ} (hεr : 0 < εr) (hεr_le : εr ≤ 1 / 100)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hεr1 : εr1 = εr ^ 2 / 256 * D ^ (4 * (2 * A + B))) :
    Real.sqrt (Real.sqrt εr1) ≤ D ^ (2 * A) / 40 := by
  have hy : 0 ≤ D ^ (2 * A) / 40 := by positivity
  rw [Real.sqrt_le_left hy, Real.sqrt_le_left (by positivity)]
  have hsq : εr ^ 2 ≤ 1 / 10000 := by nlinarith
  have hpow : D ^ (4 * (2 * A + B)) ≤ D ^ (8 * A) :=
    pow_le_pow_of_le_one hD0 hD1 (by omega)
  have : ((D ^ (2 * A) / 40) ^ 2) ^ 2 = D ^ (8 * A) / 2560000 := by
    rw [← pow_mul, div_pow, ← pow_mul]; norm_num; ring_nf
  rw [this, hεr1]
  have h0 : 0 ≤ D ^ (8 * A) := pow_nonneg hD0 _
  have h1 : 0 ≤ D ^ (4 * (2 * A + B)) := pow_nonneg hD0 _
  nlinarith

/-- The final real-number assembly. -/
private lemma final_arith {X NG σ' σ2 σ3 pT ε1 nb a NS cN cS S2 S3 w w3 Q q Dm β : ℝ}
    (hX : X ≤ (1 + ε1) * pT * σ2 + nb * (a * σ3))
    (hNG0 : 0 ≤ NG) (hσ' : 0 ≤ σ') (hσ2 : 0 ≤ σ2) (hσ3 : 0 ≤ σ3) (hpT : 0 ≤ pT)
    (ha : 0 ≤ a) (hnb0 : 0 ≤ nb) (hcN : 0 ≤ cN) (hcS : 0 ≤ cS) (_hε0 : 0 ≤ ε1) (hε1 : ε1 ≤ 1)
    (_hq0 : 0 ≤ q) (hNS0 : 0 ≤ NS) (hDm : 0 ≤ Dm) (hS3 : 0 ≤ S3)
    (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hw : 1 / 2 ≤ w) (hw3 : 1 / 2 ≤ w3) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 16)
    (hNG : NG ≤ (1 + β) * cN) (hNS : NS ≤ (1 + β) * cS) (hnb : nb ≤ 2 * q * NS)
    (hq : q ≤ Dm / 40) (hU : pT * cN * Q ≤ S2) (hT2 : w * S2 * σ2 ≤ σ')
    (hN : cS * cN * a * Dm ≤ S3) (hT3 : w3 * S3 * σ3 ≤ σ') :
    X * NG ≤ 10 / Q * σ' := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
  have hβ1 : (0:ℝ) ≤ 1 + β := by linarith only [hβ0]
  -- useful part
  have hA1 : pT * σ2 * NG ≤ pT * σ2 * ((1 + β) * cN) :=
    mul_le_mul_of_nonneg_left hNG (mul_nonneg hpT hσ2)
  have hA2 : Q * ((1 + β) * cN) * pT * σ2 ≤ (1 + β) * S2 * σ2 := by
    have := mul_le_mul_of_nonneg_right hU (mul_nonneg hβ1 hσ2)
    linarith only [this]
  have hS2σ : S2 * σ2 ≤ 2 * σ' := by
    have h0 : 0 ≤ S2 * σ2 :=
      le_trans (mul_nonneg (mul_nonneg (mul_nonneg hpT hcN) hQ.le) hσ2)
        (mul_le_mul_of_nonneg_right hU hσ2)
    have := mul_le_mul_of_nonneg_right hw h0
    linarith only [this, hT2]
  have hA : Q * (pT * σ2 * NG) ≤ 2 * (1 + β) * σ' := by
    have h1 : Q * (pT * σ2 * NG) ≤ Q * (pT * σ2 * ((1 + β) * cN)) :=
      mul_le_mul_of_nonneg_left hA1 hQ.le
    have h2 := mul_le_mul_of_nonneg_left hS2σ hβ1
    linarith only [h1, h2, hA2]
  -- non-useful part
  have hB1 : nb * (a * σ3) * NG ≤ (2 * q * NS) * (a * σ3) * NG :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnb (mul_nonneg ha hσ3)) hNG0
  have hB2 : (2 * q * NS) * (a * σ3) * NG ≤ (2 * (Dm / 40) * ((1 + β) * cS)) * (a * σ3) *
      ((1 + β) * cN) := by
    apply mul_le_mul _ hNG hNG0 (by positivity)
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg ha hσ3)
    apply mul_le_mul (by linarith only [hq]) hNS hNS0 (by positivity)
  have hS3σ : S3 * σ3 ≤ 2 * σ' := by
    have h0 : 0 ≤ S3 * σ3 := mul_nonneg hS3 hσ3
    have := mul_le_mul_of_nonneg_right hw3 h0
    linarith only [this, hT3]
  have hB3 : (2 * (Dm / 40) * ((1 + β) * cS)) * (a * σ3) * ((1 + β) * cN) =
      (1 + β) ^ 2 / 20 * σ3 * (cS * cN * a * Dm) := by ring
  have hB4 : (1 + β) ^ 2 / 20 * σ3 * (cS * cN * a * Dm) ≤ (1 + β) ^ 2 / 20 * σ3 * S3 :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have hB : nb * (a * σ3) * NG ≤ (1 + β) ^ 2 / 20 * (2 * σ') := by
    have h5 : (1 + β) ^ 2 / 20 * (S3 * σ3) ≤ (1 + β) ^ 2 / 20 * (2 * σ') :=
      mul_le_mul_of_nonneg_left hS3σ (by positivity)
    have h6 : (1 + β) ^ 2 / 20 * σ3 * S3 = (1 + β) ^ 2 / 20 * (S3 * σ3) := by ring
    linarith only [hB1, hB2, hB3, hB4, h5, h6]
  have hBQ : Q * (nb * (a * σ3) * NG) ≤ nb * (a * σ3) * NG := by
    have : 0 ≤ nb * (a * σ3) * NG := by positivity
    simpa using mul_le_mul_of_nonneg_right hQ1 this
  have hXN : Q * (X * NG) ≤ Q * (((1 + ε1) * pT * σ2 + nb * (a * σ3)) * NG) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX hNG0) hQ.le
  have hsplit : Q * (((1 + ε1) * pT * σ2 + nb * (a * σ3)) * NG) =
      (1 + ε1) * (Q * (pT * σ2 * NG)) + Q * (nb * (a * σ3) * NG) := by ring
  have hU' : (1 + ε1) * (Q * (pT * σ2 * NG)) ≤ 2 * (2 * (1 + β) * σ') := by
    have h0 : 0 ≤ Q * (pT * σ2 * NG) := by positivity
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hε1] : 1 + ε1 ≤ 2) h0
    linarith only [h1, hA]
  have hc1 : β * σ' ≤ 1 / 16 * σ' := mul_le_mul_of_nonneg_right hβ hσ'
  have hc2 : β * (β * σ') ≤ 1 / 16 * (1 / 16 * σ') :=
    mul_le_mul hβ hc1 (mul_nonneg hβ0 hσ') (by norm_num)
  have hfin : X * NG * Q = Q * (X * NG) := by ring
  rw [hfin]
  have hexp : (1 + β) ^ 2 / 20 * (2 * σ') = (σ' + 2 * (β * σ') + β * (β * σ')) / 10 := by ring
  linarith only [hXN, hsplit, hU', hBQ, hB, hexp, hc1, hc2, hσ']

/-! ## Fibre sums and counting -/

/-- Disjoint fibres: `∑_{b ∈ A} |{a ∈ S : ρ a = b}| ≤ |S|`. -/
private lemma sum_fiber_le {α β : Type*} [Fintype α] [DecidableEq β] (S : Set α) (ρ : α → β)
    (A : Finset β) :
    ∑ b ∈ A, ({a | a ∈ S ∧ ρ a = b}.ncard : ℝ) ≤ (S.ncard : ℝ) := by
  classical
  have key : ∀ b, ({a | a ∈ S ∧ ρ a = b}.ncard) =
      (S.toFinset.filter (fun a => ρ a = b)).card := by
    intro b
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  simp_rw [key]
  rw [Set.ncard_eq_toFinset_card']
  have h1 := Finset.card_eq_sum_card_fiberwise (f := ρ)
    (s := S.toFinset.filter (fun a => ρ a ∈ A)) (t := A) (by
      intro x hx
      exact (Finset.mem_filter.mp hx).2)
  have h2 : (S.toFinset.filter (fun a => ρ a ∈ A)).card ≤ S.toFinset.card :=
    Finset.card_filter_le _ _
  have h3 : ∀ b ∈ A, ((S.toFinset.filter (fun a => ρ a ∈ A)).filter (fun a => ρ a = b)) =
      S.toFinset.filter (fun a => ρ a = b) := by
    intro b hb
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ hb⟩, h'⟩
  have h4 : ∑ b ∈ A, ((S.toFinset.filter (fun a => ρ a ∈ A)).filter (fun a => ρ a = b)).card =
      ∑ b ∈ A, (S.toFinset.filter (fun a => ρ a = b)).card :=
    Finset.sum_congr rfl (fun b hb => by rw [h3 b hb])
  rw [h1, h4] at h2
  exact_mod_cast h2

/-- `∑_g |N_h^* →_𝒴 J_h^*| ≤ σ(V(J_h^*))`. -/
private lemma sum_fiberStar_le (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (A : Finset ({x // x ∈ layer H U h 3} → Fin N)) :
    ∑ g ∈ A, ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) ≤
      (sigma cls G ψ H 𝒴 (U \ distBall H U h 2) : ℝ) :=
  sum_fiber_le (Phi cls G ψ H 𝒴 (U \ distBall H U h 2))
    (resSub (layer_three_subset_star H U h)) A

/-- `|N_h^* →_𝒴 J_h^*| ≤ σ(V(J_h'))` (a map in the fibre is determined by its values on
`L_3` and on `V(J_h') = U ∖ B_3`). -/
private lemma fiberStar_le (cls : Fin N → Fin r) (G : ℕ → Set (Finset (Fin N)))
    (ψ : Fin m → Fin r) (H : Finset (Finset (Fin m))) (𝒴 : Finset (Finset (Finset (Fin N))))
    (U : Finset (Fin m)) (h : Fin m) (g : {x // x ∈ layer H U h 3} → Fin N) :
    ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) ≤
      (sigma cls G ψ H 𝒴 (U \ distBall H U h 3) : ℝ) := by
  have hsub : U \ distBall H U h 3 ⊆ U \ distBall H U h 2 :=
    Finset.sdiff_subset_sdiff (le_refl U) (distBall_mono H U h (by norm_num))
  unfold sigma
  refine Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (fun φ => resSub hsub φ)
    (fun φ hφ => Phi_restrict cls G ψ H 𝒴 hsub hφ.1) ?_ (Set.toFinite _))
  intro φ1 h1 φ2 h2 heq
  funext x
  by_cases hx : x.1 ∈ distBall H U h 3
  · have hL : x.1 ∈ layer H U h 3 := by
      show x.1 ∈ distBall H U h 3 \ distBall H U h 2
      exact Finset.mem_sdiff.mpr ⟨hx, (Finset.mem_sdiff.mp x.2).2⟩
    have e1 := congrFun h1.2 ⟨x.1, hL⟩
    have e2 := congrFun h2.2 ⟨x.1, hL⟩
    exact e1.trans e2.symm
  · have hx' : x.1 ∈ U \ distBall H U h 3 :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hx⟩
    exact congrFun heq ⟨x.1, hx'⟩

/-- Upper half of the counting lemma for an induced subcomplex of `∂H`. -/
private lemma copies_le_of_counts {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {d : ℕ → ℝ} {s : ℕ} {β : ℝ} {L : ℕ}
    (hψ : IsPartite ψ H) (hcnt : CountsAt cls G d s β L) (S : Finset (Fin m))
    (hS : S.card ≤ L) :
    ((Copies r cls G ψ (bdry H) S).ncard : ℝ) ≤
      (1 + β) * ((s : ℝ) ^ S.card * ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i S) := by
  have := (abs_le.mp (countsAt_induced hcnt (bdry_isComplex ψ H hψ) S hS)).2
  linarith

/-- Useful partners: `|N_h ∪ N_h^* → ℱ| ≤ (1 + ε) · pairTarget`. -/
private lemma extTo_le_useful {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {d : ℕ → ℝ} {s : ℕ} {ε : ℝ}
    {U : Finset (Fin m)} {h : Fin m} {f₀ : {x // x ∈ nbrSet H U h} → Fin N}
    {g : {x // x ∈ layer H U h 3} → Fin N} (hU : IsUseful cls G ψ H d s ε U h f₀ g) :
    ((ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h) (glueOn f₀ g)).ncard : ℝ) ≤
      (1 + ε) * pairTarget (r := r) H d s U h := by
  have h1 : (ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h) (glueOn f₀ g)).ncard ≤
      (ExtToL (r - 1) (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
        (glueOn f₀ g)).ncard := by
    rw [extTo_eq_extToL]
    exact Set.ncard_le_ncard (extToL_mono_top _ _ (Nat.sub_le r 1)) (Set.toFinite _)
  have h2 := (abs_le.mp hU.2).2
  have h1' : ((ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
      (glueOn f₀ g)).ncard : ℝ) ≤ ((ExtToL (r - 1) (cls := cls) G ψ (bdry H)
        (pairSet_subset_fSet H U h) (glueOn f₀ g)).ncard : ℝ) := by exact_mod_cast h1
  linarith

private lemma pairTarget_nonneg {H : Finset (Finset (Fin m))} {d : ℕ → ℝ} {s : ℕ}
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (U : Finset (Fin m)) (h : Fin m) :
    0 ≤ pairTarget (r := r) H d s U h :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (prod_pow_nonneg hd _ _ (Nat.sub_le r 1))

/-- The useful / non-useful split of the 3-shell decomposition. -/
private lemma fiber_split {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {d : ℕ → ℝ} {s : ℕ} {ε : ℝ} (hcls : ClassesOfSize cls s)
    (hd : ∀ i, 2 ≤ i → i ≤ r → 0 < d i ∧ d i ≤ 1) (hε : 0 ≤ ε)
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U) (f₀ : {x // x ∈ nbrSet H U h} → Fin N) :
    ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ) ≤
      (1 + ε) * pairTarget (r := r) H d s U h *
          (sigma cls G ψ H 𝒴 (U \ distBall H U h 2) : ℝ) +
        ((badPartners cls G ψ H d s ε U h f₀).ncard : ℝ) *
          ((s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) *
            (sigma cls G ψ H 𝒴 (U \ distBall H U h 3) : ℝ)) := by
  classical
  set C := Finset.univ.filter (· ∈ Copies r cls G ψ (bdry H) (layer H U h 3)) with hC
  set pT := pairTarget (r := r) H d s U h
  set a := (s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) with ha_def
  set σ3 := (sigma cls G ψ H 𝒴 (U \ distBall H U h 3) : ℝ)
  have hpT := pairTarget_nonneg (H := H) (s := s) hd U h
  refine (fiberN_le_sum (cls := cls) (G := G) (ψ := ψ) (H := H) (𝒴 := 𝒴) U h hh f₀).trans ?_
  have hterm : ∀ g ∈ C,
      ((ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
            (glueOn f₀ g)).ncard : ℝ) * ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) ≤
        (1 + ε) * pT * ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) +
          (if IsUseful cls G ψ H d s ε U h f₀ g then 0 else a * σ3) := by
    intro g _
    have hF0 : (0 : ℝ) ≤ (fiberStar cls G ψ H 𝒴 U h g).ncard := Nat.cast_nonneg _
    split_ifs with hu
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (extTo_le_useful hu) hF0
    · have hE : ((ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
          (glueOn f₀ g)).ncard : ℝ) ≤ a := by
        have := extToL_le hcls G ψ (bdry H) r (pairSet_subset_fSet H U h) (glueOn f₀ g)
        rw [← extTo_eq_extToL] at this
        rw [ha_def]
        exact_mod_cast this
      have hFs := fiberStar_le cls G ψ H 𝒴 U h g
      have h0 : 0 ≤ (1 + ε) * pT * ((fiberStar cls G ψ H 𝒴 U h g).ncard : ℝ) :=
        mul_nonneg (mul_nonneg (by linarith) hpT) hF0
      have hE0 : (0 : ℝ) ≤ (ExtTo (cls := cls) G ψ (bdry H) (pairSet_subset_fSet H U h)
          (glueOn f₀ g)).ncard := Nat.cast_nonneg _
      have := mul_le_mul hE hFs hF0 (by positivity)
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul]
  have hbad : ((C.filter (fun g => ¬ IsUseful cls G ψ H d s ε U h f₀ g)).card : ℝ) =
      ((badPartners cls G ψ H d s ε U h f₀).ncard : ℝ) := by
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    simp [C, badPartners]
  rw [hbad]
  have := sum_fiberStar_le cls G ψ H 𝒴 U h C
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ε) hpT)
  linarith

/-- **Fibre bound for `N_h ∈ 𝒰`.** -/
lemma fiberN_le_good {cls : Fin N → Fin r} {G : ℕ → Set (Finset (Fin N))}
    {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {𝒴 : Finset (Finset (Finset (Fin N)))}
    {Δ : ℕ} {d : ℕ → ℝ} {s : ℕ} {α' c : ℝ} (hB : Basic31 cls G ψ H Δ d s α' c)
    (hcnt : CountsAt cls G d s (α' / 16) ((Δ * 2 ^ r) ^ 5))
    {εr εr1 : ℝ} (hεr : 0 < εr) (hεr_le : εr ≤ d r ^ (2 * (Δ * 2 ^ r) ^ 3) / 100)
    (hεr1_def : εr1 = εr ^ 2 / 256 *
      (∏ i ∈ Finset.Icc 2 r, d i) ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)))
    (U : Finset (Fin m)) (h : Fin m) (hh : h ∈ U)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card)
    (IH : ∀ W ⊂ U, Step31 cls G ψ H 𝒴 d s α' W)
    (f₀ : {x // x ∈ nbrSet H U h} → Fin N) (hf₀ : f₀ ∈ goodN cls G ψ H d s εr1 U h) :
    ((fiberN cls G ψ H 𝒴 U h f₀).ncard : ℝ) *
        ((Copies r cls G ψ (bdry H) (nbrSet H U h)).ncard : ℝ) ≤
      10 / d r ^ ((Δ * 2 ^ r) ^ 3) * (sigma cls G ψ H 𝒴 (U.erase h) : ℝ) := by
  classical
  have hr3 := hB.hr
  have hd := hB.hd
  have hψ := hB.hψ
  have hdeg := hB.hdeg
  have hΔ := hB.hΔ
  have hα := hB.hα'
  have hα1 := hB.hα'1
  have hΔc1 : 1 ≤ Δ * 2 ^ r := Nat.mul_pos (by omega) (by positivity)
  have hD5 : (1 : ℝ) ≤ (((Δ * 2 ^ r : ℕ) : ℝ)) ^ 5 :=
    one_le_pow₀ (by exact_mod_cast hΔc1)
  have hα4 : α' ≤ 1 / 4 := by
    have h4 : α' * (4 * (((Δ * 2 ^ r : ℕ) : ℝ)) ^ 5) ≤ 1 := by
      rw [le_div_iff₀ (by linarith)] at hα1; exact hα1
    nlinarith
  -- cardinalities
  have hcP := card_pairSet H U h
  have hcF := card_fSet H U h
  have hstar2 := card_star_add H hh 2
  have hd2 := card_distBall_two_sdiff H U h
  have hstar3 : (U \ distBall H U h 3).card + (fSet H U h).card = (U.erase h).card :=
    card_star_add H hh 3
  have hFle := card_fSet_le hψ hdeg hΔ U h
  have hNb : (nbrSet H U h).card ≤ (Δ * 2 ^ r) ^ 5 := by
    rw [nbrSet_eq_layer_one]
    exact (card_layer_le hψ hdeg U h 1).trans (by rw [pow_one]; exact Nat.le_self_pow (by norm_num) _)
  have hL3 : (layer H U h 3).card ≤ (Δ * 2 ^ r) ^ 5 :=
    (card_layer_le hψ hdeg U h 3).trans (Nat.pow_le_pow_right hΔc1 (by norm_num))
  have h35 : (Δ * 2 ^ r) ^ 3 ≤ (Δ * 2 ^ r) ^ 5 := Nat.pow_le_pow_right hΔc1 (by norm_num)
  -- the parameters
  set D := ∏ i ∈ Finset.Icc 2 r, d i with hD_def
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; exact (hd i h1 h2).1.le
  have hD1 : D ≤ 1 := Finset.prod_le_one₀ (fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; exact (hd i h1 h2).1.le) (fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; exact (hd i h1 h2).2)
  have hdr := hd r (by omega) le_rfl
  have hεr100 : εr ≤ 1 / 100 := by
    have : d r ^ (2 * (Δ * 2 ^ r) ^ 3) ≤ 1 := pow_le_one₀ hdr.1.le hdr.2
    linarith
  have hε0 : 0 ≤ εr1 := by
    rw [hεr1_def]; exact mul_nonneg (by positivity) (pow_nonneg hD0 _)
  have hε1 : εr1 ≤ 1 := by
    rw [hεr1_def]
    have h1 : D ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)) ≤ 1 := pow_le_one₀ hD0 hD1
    have h2 : εr ^ 2 / 256 ≤ 1 := by nlinarith
    calc εr ^ 2 / 256 * D ^ (4 * (2 * (Δ * 2 ^ r) ^ 4 + (Δ * 2 ^ r) ^ 2)) ≤ 1 * 1 :=
          mul_le_mul h2 h1 (pow_nonneg hD0 _) (by norm_num)
      _ = 1 := by ring
  have hq := sqrt_sqrt_le (A := (Δ * 2 ^ r) ^ 4) (B := (Δ * 2 ^ r) ^ 2) hεr hεr100 hD0 hD1
    hεr1_def
  -- the split, counting and telescoping inputs
  have hX := fiber_split (G := G) (ψ := ψ) (𝒴 := 𝒴) hB.hcls hd hε0 U h hh f₀
  have hNG := copies_le_of_counts (cls := cls) (G := G) hψ hcnt (nbrSet H U h) hNb
  have hNS := copies_le_of_counts (cls := cls) (G := G) hψ hcnt (layer H U h 3) hL3
  have hα'1 : α' ≤ 1 := by linarith
  have hT2 := sigma_telescopeC hd hα'1 IH (U \ distBall H U h 2) (U.erase h)
    (star_subset_erase H U h 2) (Finset.erase_ssubset hh)
  have hT3 := sigma_telescopeC hd hα'1 IH (U \ distBall H U h 3) (U.erase h)
    (star_subset_erase H U h 3) (Finset.erase_ssubset hh)
  unfold teleFactor at hT2 hT3
  have hw := pow_one_sub_ge (k := (U.erase h).card - (U \ distBall H U h 2).card) hα hD5 hα1
    (by
      have : (U.erase h).card - (U \ distBall H U h 2).card ≤ 2 * (Δ * 2 ^ r) ^ 5 := by omega
      exact_mod_cast this)
  have hw3 := pow_one_sub_ge (k := (U.erase h).card - (U \ distBall H U h 3).card) hα hD5 hα1
    (by
      have : (U.erase h).card - (U \ distBall H U h 3).card ≤ 2 * (Δ * 2 ^ r) ^ 5 := by omega
      exact_mod_cast this)
  -- exponent bookkeeping
  have hU : pairTarget (r := r) H d s U h *
      ((s : ℝ) ^ (nbrSet H U h).card *
        ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (nbrSet H U h)) *
      d r ^ ((Δ * 2 ^ r) ^ 3) ≤
      (s : ℝ) ^ ((U.erase h).card - (U \ distBall H U h 2).card) *
        ∏ i ∈ Finset.Icc 2 r,
          d i ^ (edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 2)) := by
    have hsk : (fSet H U h).card - (pairSet H U h).card + (nbrSet H U h).card =
        (U.erase h).card - (U \ distBall H U h 2).card := by omega
    have hprod := prod_useful_le hr3 hd
      (fun i => edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (pairSet H U h))
      (fun i => edgesIn (bdry H) i (nbrSet H U h))
      (fun i => edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 2))
      ((Δ * 2 ^ r) ^ 3)
      (fun i hi2 _ => by
        have E3 := edgesIn_star_sub H hh hi2
        have E2 := edgesIn_pairSet H U h hi2
        have hm := edgesIn_monoC (bdry H) i (pairSet_subset_fSet H U h)
        omega)
      (by
        have E3 := edgesIn_star_sub H hh (i := r) (by omega)
        have E2 := edgesIn_pairSet H U h (i := r) (by omega)
        have E4 := edgesIn_top_fSet_le hψ hdeg (by omega) U h
        have hm := edgesIn_monoC (bdry H) r (pairSet_subset_fSet H U h)
        omega)
    calc _ = (s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card + (nbrSet H U h).card) *
          ((∏ i ∈ Finset.Icc 2 (r - 1),
              d i ^ (edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (pairSet H U h))) *
            (∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (nbrSet H U h)) *
            d r ^ ((Δ * 2 ^ r) ^ 3)) := by
          unfold pairTarget; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [hsk]
  have hN : ((s : ℝ) ^ (layer H U h 3).card *
        ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (layer H U h 3)) *
      ((s : ℝ) ^ (nbrSet H U h).card *
        ∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (nbrSet H U h)) *
      (s : ℝ) ^ ((fSet H U h).card - (pairSet H U h).card) * D ^ (2 * (Δ * 2 ^ r) ^ 4) ≤
      (s : ℝ) ^ ((U.erase h).card - (U \ distBall H U h 3).card) *
        ∏ i ∈ Finset.Icc 2 r,
          d i ^ (edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 3)) := by
    have hsk : (layer H U h 3).card + (nbrSet H U h).card +
        ((fSet H U h).card - (pairSet H U h).card) =
        (U.erase h).card - (U \ distBall H U h 3).card := by omega
    have hprod := prod_bad_le hd
      (fun i => edgesIn (bdry H) i (layer H U h 3) + edgesIn (bdry H) i (nbrSet H U h))
      (fun i => edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 3))
      (2 * (Δ * 2 ^ r) ^ 4)
      (fun i h1 _ => by
        have := edgesIn_prime_sub_le hψ hdeg hΔ U h h1
        omega)
    have hpm : (∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (layer H U h 3)) *
        (∏ i ∈ Finset.Icc 2 r, d i ^ edgesIn (bdry H) i (nbrSet H U h)) =
        ∏ i ∈ Finset.Icc 2 r,
          d i ^ (edgesIn (bdry H) i (layer H U h 3) + edgesIn (bdry H) i (nbrSet H U h)) := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [pow_add]
    calc _ = (s : ℝ) ^ ((layer H U h 3).card + (nbrSet H U h).card +
            ((fSet H U h).card - (pairSet H U h).card)) *
          ((∏ i ∈ Finset.Icc 2 r,
            d i ^ (edgesIn (bdry H) i (layer H U h 3) + edgesIn (bdry H) i (nbrSet H U h))) *
            D ^ (2 * (Δ * 2 ^ r) ^ 4)) := by
          rw [pow_add, pow_add, ← hpm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [hsk]
  refine final_arith hX (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (pairTarget_nonneg hd U h) (by positivity) (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (prod_pow_nonneg hd r _ le_rfl))
    (mul_nonneg (by positivity) (prod_pow_nonneg hd r _ le_rfl)) hε0 hε1
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _) (pow_nonneg hD0 _)
    (mul_nonneg (by positivity) (prod_pow_nonneg hd r _ le_rfl))
    (pow_pos hdr.1 _) (pow_le_one₀ hdr.1.le hdr.2) hw hw3 (by positivity) (by linarith)
    hNG hNS hf₀.2 hq hU ?_ hN ?_
  · calc _ = (1 - α') ^ ((U.erase h).card - (U \ distBall H U h 2).card) *
            (s : ℝ) ^ ((U.erase h).card - (U \ distBall H U h 2).card) *
            (∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (U.erase h) -
              edgesIn (bdry H) i (U \ distBall H U h 2))) *
            (sigma cls G ψ H 𝒴 (U \ distBall H U h 2) : ℝ) := by ring
      _ ≤ _ := hT2
  · calc _ = (1 - α') ^ ((U.erase h).card - (U \ distBall H U h 3).card) *
            (s : ℝ) ^ ((U.erase h).card - (U \ distBall H U h 3).card) *
            (∏ i ∈ Finset.Icc 2 r, d i ^ (edgesIn (bdry H) i (U.erase h) -
              edgesIn (bdry H) i (U \ distBall H U h 3))) *
            (sigma cls G ψ H 𝒴 (U \ distBall H U h 3) : ℝ) := by ring
      _ ≤ _ := hT3

end CubicSize
