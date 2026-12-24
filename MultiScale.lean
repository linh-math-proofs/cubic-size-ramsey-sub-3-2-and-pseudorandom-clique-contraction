module

public import CoverWeight
public import CamposCheng

@[expose] public section

/-! # MultiScale: `r`-partite `r`-graph containers with a direct edge-count bound (Theorem 4.2)

Theorem 4.2 of the source proof (main branch `q₀ < δ`, forced by `N ≥ N₁`).  Let `𝓗_H` be the
`e(H)`-uniform copy hypergraph on the `C(N, r)` `r`-subsets of `Fin N` whose edges are the edge
images of embeddings of `H`.  Apply `camposCheng` at `q₀ = C_wt N^{-1/θ}` and `δ = (2C₁)^{-r}`
(Lemma 4.1): fingerprints have size `≤ 2^14 q₀ log C(N,r) log e(H) C(N,r)/δ ≤
C N^{r - 1/θ} (log N)^2`; every `H`-free `r`-graph `G` is an independent set of `𝓗_H`; and the
light cover of each container `X_S` covers all copies of `H` in `X_S`, so Lemma 4.1 gives
`e(X_S) ≤ α C(N, r)`.  (The factor `L(N, H)` of the source is replaced by `(log N)^2`, since
`e(H) ≤ Δ n ≤ N`.)
-/

namespace CubicSize

open Finset

/-! ## `r`-subsets of `Fin N` as the vertex type of the copy hypergraph -/

/-- The `r`-subsets of `Fin N` (the edges of `K_N^{(r)}`), as a finite type. -/
abbrev RSet (N r : ℕ) := {e : Finset (Fin N) // e.card = r}

/-- An `r`-graph on `Fin N`, viewed as a set of vertices of the copy hypergraph. -/
def toEdges (N r : ℕ) (E : Finset (Finset (Fin N))) : Finset (RSet N r) :=
  E.subtype (fun e => e.card = r)

/-- A set of vertices of the copy hypergraph, viewed as an `r`-graph on `Fin N`. -/
def ofEdges (N r : ℕ) (T : Finset (RSet N r)) : Finset (Finset (Fin N)) :=
  T.map (Function.Embedding.subtype _)

section RSetAux

variable {N r : ℕ}

private lemma mem_toEdges {E : Finset (Finset (Fin N))} {a : RSet N r} :
    a ∈ toEdges N r E ↔ a.1 ∈ E := Finset.mem_subtype

private lemma mem_ofEdges {T : Finset (RSet N r)} {x : Finset (Fin N)} :
    x ∈ ofEdges N r T ↔ ∃ a ∈ T, a.1 = x := by
  simp [ofEdges]

private lemma toEdges_ofEdges (T : Finset (RSet N r)) : toEdges N r (ofEdges N r T) = T := by
  ext a
  rw [mem_toEdges, mem_ofEdges]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact (Subtype.ext hba : b = a) ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

private lemma ofEdges_toEdges {E : Finset (Finset (Fin N))} (hE : IsUnif r E) :
    ofEdges N r (toEdges N r E) = E :=
  Finset.subtype_map_of_mem hE

private lemma ofEdges_toEdges_subset (E : Finset (Finset (Fin N))) :
    ofEdges N r (toEdges N r E) ⊆ E := by
  unfold ofEdges toEdges
  rw [Finset.subtype_map]
  exact Finset.filter_subset _ _

private lemma card_ofEdges (T : Finset (RSet N r)) : (ofEdges N r T).card = T.card :=
  Finset.card_map _

private lemma ofEdges_mono {T T' : Finset (RSet N r)} (h : T ⊆ T') :
    ofEdges N r T ⊆ ofEdges N r T' :=
  Finset.map_subset_map.2 h

private lemma ofEdges_unif (T : Finset (RSet N r)) : IsUnif r (ofEdges N r T) := by
  intro e he
  obtain ⟨a, -, rfl⟩ := mem_ofEdges.1 he
  exact a.2

private lemma ofEdges_injective : Function.Injective (ofEdges N r) :=
  Finset.map_injective _

private lemma card_rset : Fintype.card (RSet N r) = N.choose r := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

end RSetAux

/-! ## Real-number estimates (main branch `q₀ < δ`, fingerprint size) -/

/-- For `N > K^θ` (`K ≥ 1`, `θ > 0`) and `P D ≤ K`: `P N^{-1/θ} < D⁻¹`, i.e. `q₀ < δ`. -/
private lemma q_lt_delta {P D K θ : ℝ} {N : ℕ} (hD : 0 < D) (hK : 0 ≤ K)
    (hPD : P * D ≤ K) (hθ : 0 < θ) (hN : K ^ θ < N) :
    P * (N : ℝ) ^ (-(1 / θ)) < D⁻¹ := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKθ : 0 ≤ K ^ θ := Real.rpow_nonneg hK θ
  have ht : K < (N : ℝ) ^ θ⁻¹ := by
    have := Real.rpow_lt_rpow hKθ hN (inv_pos.2 hθ)
    rwa [Real.rpow_rpow_inv hK hθ.ne'] at this
  have htpos : 0 < (N : ℝ) ^ θ⁻¹ := lt_of_le_of_lt hK ht
  rw [one_div, Real.rpow_neg hN0, ← div_eq_mul_inv, div_lt_iff₀ htpos, inv_mul_eq_div,
    lt_div_iff₀ hD]
  calc P * D ≤ K := hPD
    _ < _ := ht

/-- The Campos–Cheng fingerprint bound `2^14 q₀ log M log r' M / δ` is at most
`C N^{r - 1/θ} (log N)^2` once `M ≤ N^r`, `log M, log r' ≤ r log N` and `P D ≤ (2C₁)^{2r}`. -/
private lemma fingerprint_le {P D K θ lM lr L M : ℝ} {N r : ℕ} (hN : 0 < (N : ℝ))
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hPD : P * D ≤ K) (hL : 0 ≤ L) (hlr0 : 0 ≤ lr)
    (hlM : lM ≤ r * L) (hlr : lr ≤ r * L) (hM0 : 0 ≤ M) (hM : M ≤ (N : ℝ) ^ r) :
    2 ^ 14 * (P * (N : ℝ) ^ (-(1 / θ))) * lM * lr * M / D⁻¹ ≤
      (2 ^ 14 * (r : ℝ) ^ 2 * K) * (N : ℝ) ^ ((r : ℝ) - 1 / θ) * L ^ 2 := by
  have hNθ : (N : ℝ) ^ ((r : ℝ) - 1 / θ) = (N : ℝ) ^ r * (N : ℝ) ^ (-(1 / θ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_natCast]
  have hu : 0 ≤ (N : ℝ) ^ (-(1 / θ)) := Real.rpow_nonneg hN.le _
  rw [div_inv_eq_mul, hNθ]
  have hq : 0 ≤ P * (N : ℝ) ^ (-(1 / θ)) := mul_nonneg hP hu
  calc 2 ^ 14 * (P * (N : ℝ) ^ (-(1 / θ))) * lM * lr * M * D
      ≤ 2 ^ 14 * (P * (N : ℝ) ^ (-(1 / θ))) * (r * L) * (r * L) * (N : ℝ) ^ r * D := by
        gcongr
    _ = 2 ^ 14 * (r : ℝ) ^ 2 * (P * D) * ((N : ℝ) ^ r * (N : ℝ) ^ (-(1 / θ))) * L ^ 2 := by ring
    _ ≤ (2 ^ 14 * (r : ℝ) ^ 2 * K) * ((N : ℝ) ^ r * (N : ℝ) ^ (-(1 / θ))) * L ^ 2 := by
        gcongr


/-- **Theorem 4.2** (multi-scale containers, main branch). -/
theorem multiScale (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) (r Δ : ℕ) (hr : 3 ≤ r)
    (hΔ : 2 ≤ Δ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (θ : ℝ) (hθ : 1 / ((r : ℝ) - 1) ≤ θ) :
    ∃ C N₁ : ℕ, 1 ≤ C ∧ ∀ n N : ℕ, 1 ≤ n → C * n ≤ N → N₁ ≤ N →
      ∀ m : ℕ, m ≤ n → ∀ (H : Finset (Finset (Fin m))) (ψ : Fin m → Fin r), IsPartite ψ H →
        HDegLE Δ H → DensLE r θ H →
      ∃ (𝒮 : Finset (Finset (Finset (Fin N))))
        (Xc : Finset (Finset (Fin N)) → Finset (Finset (Fin N))),
        (∀ S ∈ 𝒮, (S.card : ℝ) ≤ C * (N : ℝ) ^ ((r : ℝ) - 1 / θ) * (Real.log N) ^ 2) ∧
        (∀ Gr : Finset (Finset (Fin N)), IsUnif r Gr → (∀ φ : Fin m → Fin N, ¬ IsEmb H Gr φ) →
          ∃ S ∈ 𝒮, S ⊆ Gr ∧ Gr ⊆ Xc S) ∧
        (∀ S ∈ 𝒮, ((Xc S).card : ℝ) ≤ α * N.choose r) := by
  classical
  obtain ⟨C₁, hC₁, hCW⟩ := coverWeight_supersat hReg hCount hExt hDense r Δ hr hΔ α hα hα1
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hθpos : 0 < θ := lt_of_lt_of_le (one_div_pos.2 (by linarith)) hθ
  set B : ℕ := 2 * C₁ with hB
  have hB4 : 4 ≤ B := by omega
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  set P : ℝ := (B : ℝ) ^ (r - 1) with hPdef
  set D : ℝ := (B : ℝ) ^ r with hDdef
  set K : ℝ := (B : ℝ) ^ (2 * r) with hKdef
  have hPD : P * D ≤ K := by
    rw [hPdef, hDdef, hKdef, ← pow_add]
    exact pow_le_pow_right₀ hB1 (by omega)
  have hBpow : B ≤ B ^ (2 * r) := Nat.le_self_pow (by omega) B
  refine ⟨2 ^ 14 * r ^ 2 * B ^ (2 * r), ⌈K ^ θ⌉₊ + r + 2, ?_, ?_⟩
  · have : 1 ≤ 2 ^ 14 * r ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  intro n N hn hCN hN₁ m hm H ψ hψ hdeg hdens
  have hC₁C : C₁ ≤ 2 ^ 14 * r ^ 2 * B ^ (2 * r) := by
    have : 1 ≤ 2 ^ 14 * r ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hC₁N : C₁ * n ≤ N := (Nat.mul_le_mul_right n hC₁C).trans hCN
  have hnN : n ≤ N := le_trans (Nat.le_mul_of_pos_left n (by omega)) hC₁N
  have hmN : m ≤ N := hm.trans hnN
  have hKN : K ^ θ < N := by
    have h1 := Nat.le_ceil (K ^ θ)
    have h2 : ((⌈K ^ θ⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈K ^ θ⌉₊ + 1 ≤ N)
    push_cast at h2
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- the ground set `E(K_N^{(r)})` has `M = C(N, r)` elements
  have hM2 : 2 ≤ N.choose r := by
    have := Nat.choose_le_choose r (show r + 1 ≤ N by omega)
    rw [Nat.choose_succ_self_right] at this
    omega
  have hMpos : (0 : ℝ) < N.choose r := by exact_mod_cast (by omega : 0 < N.choose r)
  have hMle : ((N.choose r : ℕ) : ℝ) ≤ (N : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow N r
  have hMlt : ((N.choose r : ℕ) : ℝ) < (N : ℝ) ^ r := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) r N
    have hfac : (2 : ℝ) ≤ r.factorial := by
      exact_mod_cast (show 2 ≤ r by omega).trans (Nat.self_le_factorial r)
    have hNr : 0 < (N : ℝ) ^ r := by positivity
    have h3 : (N : ℝ) ^ r / r.factorial ≤ (N : ℝ) ^ r / 2 :=
      div_le_div_of_nonneg_left hNr.le (by norm_num) hfac
    linarith
  have hHM : H.card ≤ N.choose r := by
    have hsub : H ⊆ (univ : Finset (Fin m)).powersetCard r := fun e he =>
      mem_powersetCard.2 ⟨subset_univ _, (hψ e he).1⟩
    calc H.card ≤ _ := card_le_card hsub
      _ = m.choose r := by rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ N.choose r := Nat.choose_le_choose r hmN
  have hlM : Real.log (N.choose r : ℕ) ≤ r * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log hMpos hMle
  -- the copy hypergraph `𝓗_H` on `E(K_N^{(r)})`
  set Kall : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard r with hKall
  set 𝓗 : Finset (Finset (RSet N r)) :=
    ((univ : Finset (Fin m → Fin N)).filter (fun φ => IsEmb H Kall φ)).image
      (fun φ => toEdges N r (edgeImg φ H)) with h𝓗
  set r' : ℕ := max 2 H.card with hr'
  have hlr : Real.log r' ≤ r * Real.log N := by
    refine le_trans ?_ hlM
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < r'))
      (by exact_mod_cast (max_le hM2 hHM))
  have hb : ∀ e ∈ 𝓗, e.card ≤ r' := by
    intro e he
    obtain ⟨φ, -, rfl⟩ := mem_image.1 he
    calc (toEdges N r (edgeImg φ H)).card ≤ (edgeImg φ H).card := by
          unfold toEdges; rw [card_subtype]; exact card_filter_le _ _
      _ ≤ H.card := card_image_le
      _ ≤ r' := le_max_right _ _
  have hV : 2 ≤ Fintype.card (RSet N r) := by rw [card_rset]; exact hM2
  set q₀ : ℝ := P * (N : ℝ) ^ (-(1 / θ)) with hq₀
  have hD0 : 0 < D := by positivity
  have hq0 : 0 < q₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos hNpos _)
  have hqδ : q₀ < D⁻¹ := q_lt_delta hD0 (by positivity) hPD hθpos hKN
  have hδ : D⁻¹ < 1 / 2 := by
    have hDB : (B : ℝ) ≤ D := le_self_pow₀ hB1 (by omega)
    have : (4 : ℝ) ≤ D := le_trans (by exact_mod_cast hB4) hDB
    rw [inv_eq_one_div, div_lt_div_iff₀ hD0 (by norm_num)]
    linarith
  obtain ⟨𝒮₀, g, hcont, hS₀⟩ :=
    camposCheng 𝓗 r' (le_max_left _ _) hb hV q₀ D⁻¹ hq0 hqδ hδ
  refine ⟨𝒮₀.image (ofEdges N r), fun S => ofEdges N r (g (toEdges N r S)), ?_, ?_, ?_⟩
  · -- (1) fingerprint size
    intro S hS
    obtain ⟨S₀, hS₀m, rfl⟩ := mem_image.1 hS
    have h1 := (hS₀ S₀ hS₀m).1
    rw [card_rset] at h1
    rw [card_ofEdges]
    have h2 := fingerprint_le (θ := θ) (lM := Real.log (N.choose r : ℕ)) (lr := Real.log r')
      (L := Real.log N) (M := ((N.choose r : ℕ) : ℝ)) hNpos (by positivity) hD0.le hPD
      (Real.log_natCast_nonneg N) (Real.log_natCast_nonneg _)
      hlM hlr (Nat.cast_nonneg _) hMle
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [hKdef]
    push_cast
    ring
  · -- (2) every `H`-free `Gr` is an independent set of `𝓗_H`
    intro Gr hGr hfree
    have hind : ∀ e ∈ 𝓗, ¬ e ⊆ toEdges N r Gr := by
      intro e he hsub
      obtain ⟨φ, hφ, rfl⟩ := mem_image.1 he
      have hφ' := (mem_filter.1 hφ).2
      refine hfree φ ⟨hφ'.1, fun f hf => ?_⟩
      have hcard : (f.image φ).card = r := by
        rw [card_image_of_injective _ hφ'.1]; exact (hψ f hf).1
      have hmem : (⟨f.image φ, hcard⟩ : RSet N r) ∈ toEdges N r (edgeImg φ H) :=
        mem_toEdges.2 (mem_image_of_mem _ hf)
      exact mem_toEdges.1 (hsub hmem)
    obtain ⟨S₀, hS₀m, hS₀I, hIg⟩ := hcont _ hind
    refine ⟨ofEdges N r S₀, mem_image_of_mem _ hS₀m, ?_, ?_⟩
    · calc ofEdges N r S₀ ⊆ ofEdges N r (toEdges N r Gr) := ofEdges_mono hS₀I
        _ = Gr := ofEdges_toEdges hGr
    · show Gr ⊆ ofEdges N r (g (toEdges N r (ofEdges N r S₀)))
      rw [toEdges_ofEdges]
      calc Gr = ofEdges N r (toEdges N r Gr) := (ofEdges_toEdges hGr).symm
        _ ⊆ _ := ofEdges_mono hIg
  · -- (3) container bound via Lemma 4.1 applied to the light cover
    intro S hS
    obtain ⟨S₀, hS₀m, rfl⟩ := mem_image.1 hS
    show ((ofEdges N r (g (toEdges N r (ofEdges N r S₀)))).card : ℝ) ≤ α * N.choose r
    rw [toEdges_ofEdges]
    obtain ⟨-, 𝓕, h𝓕, hcov, hw⟩ := hS₀ S₀ hS₀m
    refine hCW θ hθ n N hn hC₁N m hm H ψ hψ hdeg hdens q₀ le_rfl (ofEdges N r (g S₀))
      (ofEdges_unif _) (𝓕.image (ofEdges N r)) ?_ ?_ ?_
    · intro Y hY
      obtain ⟨Y', hY', rfl⟩ := mem_image.1 hY
      exact ⟨(h𝓕 Y' hY').1.map, ofEdges_mono (h𝓕 Y' hY').2⟩
    · intro φ hφ hav
      have hφK : IsEmb H Kall φ := ⟨hφ.1, fun f hf => mem_powersetCard.2
        ⟨subset_univ _, by rw [card_image_of_injective _ hφ.1]; exact (hψ f hf).1⟩⟩
      have he : toEdges N r (edgeImg φ H) ∈ 𝓗 :=
        mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hφK⟩)
      have hsub : toEdges N r (edgeImg φ H) ⊆ g S₀ := by
        intro a ha
        obtain ⟨f, hf, hfa⟩ := mem_image.1 (mem_toEdges.1 ha)
        have hx := hφ.2 f hf
        rw [hfa] at hx
        obtain ⟨b, hb, hba⟩ := mem_ofEdges.1 hx
        exact (Subtype.ext hba : b = a) ▸ hb
      obtain ⟨Y', hY', hY'e⟩ := hcov _ he hsub
      exact hav (ofEdges N r Y') (mem_image_of_mem _ hY') (h𝓕 Y' hY').1.map
        ((ofEdges_mono hY'e).trans (ofEdges_toEdges_subset _))
    · unfold coverWeight
      rw [sum_image (fun x _ y _ h => ofEdges_injective h)]
      simp only [card_ofEdges]
      have hgM : ((g S₀).card : ℝ) ≤ N.choose r := by
        have := card_le_univ (g S₀)
        rw [card_rset] at this
        exact_mod_cast this
      have hδq : 0 < D⁻¹ * q₀ := mul_pos (inv_pos.2 hD0) hq0
      calc ∑ Y ∈ 𝓕, q₀ ^ Y.card ≤ D⁻¹ * q₀ * (g S₀).card := hw
        _ ≤ D⁻¹ * q₀ * N.choose r := mul_le_mul_of_nonneg_left hgM hδq.le
        _ < D⁻¹ * q₀ * (N : ℝ) ^ r := mul_lt_mul_of_pos_left hMlt hδq

end CubicSize
