module

public import Lift
public import Ramsey
public import MultiScale
public import BinomialWeight
public import PercParams
public import PercCount

@[expose] public section

/-! # Percolation: binomial `q`-clique percolation hosts (Theorem 1.1 / Section 5.2, cubic case)

Section 5.2 of the source proof at `k = 2`, `Δ = 3`, `s = 6`, `θ = 11/6`, `r₀ = 16`,
`θ^(16) = 11/160` (`16 - 160/11 = 16/11`), `q = R_t(16)` (`ramsey_exists`),
`α = 1/(4 t C(q,16))`, specialised to a single target graph `H` (all that `RamseyArrow` needs).

Host: `G = ⋃_{Q ∈ 𝒜} K(Q)` on `Fin N`, `N ≍ C₀ n`, where `𝒜` is the `p`-random family of
`q`-subsets, `μ = C(N, q) p ≍ N^{16/11} (log N)^2`.  For a bad `t`-colouring, every `Q ∈ 𝒜`
carries a monochromatic `16`-set `M(Q)` (Ramsey); the colour-`c` `16`-graphs `𝓜_c` are
`H^(16)`-free (Lemma 2.1(3), `lift`), so Theorem 4.2 (`multiScale`) gives fingerprints `S_c` and
containers `X_c` with `e(X_c) ≤ α C(N,16)`; hence `𝒜 ⊆ 𝒬_bad` with `|𝒬_bad| ≤ C(N,q)/4`, and a
first-moment count over `(𝒜₀, S_1, …, S_t)` (`sum_bw_interval`, `binom_tail_sum`) bounds the
weight of bad realizations by `1/2`; Markov (`sum_bw_card`) bounds the weight of `|𝒜| > 4μ` by
`1/4`, so some realization is good and has `e(G) ≤ C(q,2) · 4μ` edges.

Layout:
* `host`, `host_edges_card` — the clique-union host graph and its edge count.
* `mono_free` — Lemma 2.1(3): monochromatic Ramsey sets of one colour are `H^(16)`-free.
* `bad_sandwich` — the deterministic fingerprint/container sandwich of a bad colouring.
* `qbad_card` — the double count `|𝒬_bad| ≤ t α C(q,16) C(N,q) = C(N,q)/4`.
* `bad_weight` — the first-moment bound (union over certificates `(𝒜₀, W, colour sets)`).
* `big_weight` — Markov's inequality for `|𝒜|`.
* `exists_good` — some realization is neither bad nor large.
* `params_exist` — the asymptotic choice of `N`, `p` (`μ ≍ N^{16/11}(log N)^2`).
-/

namespace CubicSize

open Finset

/-! ## The clique-union host graph -/

/-- `G(𝒜) = ⋃_{Q ∈ 𝒜} K(Q)`: distinct `u, v` are adjacent iff they lie in a common member. -/
def host {N : ℕ} (𝒜 : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ Q ∈ 𝒜, u ∈ Q ∧ v ∈ Q
  symm := ⟨fun _ _ ⟨h, Q, hQ, hu, hv⟩ => ⟨h.symm, Q, hQ, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A `q`-set spans `C(q,2)` non-diagonal unordered pairs. -/
private lemma card_nondiag_sym2 {N : ℕ} (Q : Finset (Fin N)) :
    (Q.sym2.filter (fun e => ¬ e.IsDiag)).card ≤ Q.card.choose 2 := by
  classical
  have htot := card_filter_add_card_filter_not (s := Q.sym2) (fun e : Sym2 (Fin N) => e.IsDiag)
  rw [card_sym2, Nat.choose_succ_succ, Nat.choose_one_right] at htot
  have hdiag : Q.card ≤ (Q.sym2.filter (fun e : Sym2 (Fin N) => e.IsDiag)).card := by
    have hsub : Q.image (fun a => s(a, a)) ⊆ Q.sym2.filter (fun e : Sym2 (Fin N) => e.IsDiag) := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      simp [ha]
    refine le_of_eq_of_le ?_ (card_le_card hsub)
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]
  have h2 : (Q.card).choose (Nat.succ 1) = Q.card.choose 2 := rfl
  omega

/-- `e(G(𝒜)) ≤ C(q,2) |𝒜|` when every member of `𝒜` has `q` elements. -/
lemma host_edges_card {N q : ℕ} (𝒜 : Finset (Finset (Fin N))) (h𝒜 : ∀ Q ∈ 𝒜, Q.card = q) :
    ((host 𝒜).edgeSet.ncard : ℝ) ≤ (q.choose 2 : ℝ) * 𝒜.card := by
  classical
  -- `E(G(𝒜)) ⊆ ⋃_{Q ∈ 𝒜} {non-diagonal pairs of Q}`.
  have hsub : (host 𝒜).edgeSet ⊆
      ↑(𝒜.biUnion (fun Q => Q.sym2.filter (fun e => ¬ e.IsDiag))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, Q, hQ, hu, hv⟩ := he
      simp only [coe_biUnion, coe_filter, Set.mem_iUnion, Set.mem_ofPred_eq, mem_coe]
      exact ⟨Q, hQ, by simp [hu, hv], by simpa using huv⟩
  have hcard : ((host 𝒜).edgeSet.ncard) ≤ q.choose 2 * 𝒜.card := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (card_biUnion_le).trans ?_
    rw [mul_comm]
    have := sum_le_card_nsmul 𝒜 (fun Q => (Q.sym2.filter (fun e => ¬ e.IsDiag)).card) (q.choose 2)
      (fun Q hQ => (card_nondiag_sym2 Q).trans_eq (by rw [h𝒜 Q hQ]))
    simpa using this
  exact_mod_cast hcard

/-! ## Lemma 2.1(3): monochromatic Ramsey sets are lift-free -/

/-- If no colour class of `col` restricted to `G(𝒜)` contains `H`, then for every colour `c`, any
family `𝓜` of colour-`c` monochromatic sets, each inside a member of `𝒜`, admits no embedding of
the lift `E = H^(16)` (by the shadow property of `lift`). -/
lemma mono_free {n m N t : ℕ} (H : SimpleGraph (Fin n)) (E : Finset (Finset (Fin m)))
    (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (hshadow : ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : Fin m → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W)
    (𝒜 : Finset (Finset (Fin N))) (col : Sym2 (Fin N) → Fin t)
    (hbad : ¬ ∃ i : Fin t, ∃ f : Fin n → Fin N, Function.Injective f ∧
        ∀ u v : Fin n, H.Adj u v → (host 𝒜).Adj (f u) (f v) ∧ col s(f u, f v) = i)
    (c : Fin t) (𝓜 : Finset (Finset (Fin N)))
    (h𝓜 : ∀ W ∈ 𝓜, (∃ Q ∈ 𝒜, W ⊆ Q) ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v → col s(u, v) = c) :
    ∀ φ : Fin m → Fin N, ¬ IsEmb E 𝓜 φ := by
  intro φ hφ
  apply hbad
  refine ⟨c, φ ∘ ι, hφ.1.comp hι, fun u v huv => ?_⟩
  obtain ⟨W, hW, hu, hv⟩ := hshadow N 𝓜 φ hφ u v huv
  obtain ⟨⟨Q, hQ, hWQ⟩, hmono⟩ := h𝓜 W hW
  have hne : φ (ι u) ≠ φ (ι v) := fun h => huv.ne (hι (hφ.1 h))
  exact ⟨⟨hne, Q, hQ, hWQ hu, hWQ hv⟩, hmono _ hu _ hv hne⟩

/-! ## The bad set `𝒬_bad` and its double count -/

/-- `𝒬_bad(S_1, …, S_t)`: the `q`-sets containing a `16`-set of some container `X_c = X(S_c)`. -/
noncomputable def qbad {N t : ℕ} (q : ℕ) (Xc : Finset (Finset (Fin N)) → Finset (Finset (Fin N)))
    (Sc : Fin t → Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact ((univ : Finset (Fin N)).powersetCard q).filter
    (fun Q => ∃ c : Fin t, ∃ W ∈ Xc (Sc c), W.card = 16 ∧ W ⊆ Q)

/-- Double counting: `|𝒬_bad| ≤ Σ_c e(X_c) C(N-16, q-16) ≤ t α C(N,16) C(N-16,q-16)
= t α C(q,16) C(N,q)`; with `α = 1/(4 t C(q,16))` this is `C(N,q)/4`. -/
lemma qbad_card {N t q : ℕ} (hq : 16 ≤ q) (α : ℝ) (hα : α = 1 / (4 * t * q.choose 16))
    (Xc : Finset (Finset (Fin N)) → Finset (Finset (Fin N)))
    (Sc : Fin t → Finset (Finset (Fin N))) (hX : ∀ c, ((Xc (Sc c)).card : ℝ) ≤ α * N.choose 16) :
    ((qbad q Xc Sc).card : ℝ) ≤ (N.choose q : ℝ) / 4 := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : qbad q Xc Sc = ∅ := by
      ext Q; simp [qbad]
    rw [this]; simp; positivity
  -- `𝒬_bad ⊆ ⋃_c ⋃_{W ∈ X_c, |W| = 16} {Q : |Q| = q, W ⊆ Q}`.
  set T : Finset (Fin N) → Finset (Finset (Fin N)) := fun W =>
    ((univ : Finset (Fin N)).powersetCard q).filter (fun Q => W ⊆ Q) with hT
  have hsub : qbad q Xc Sc ⊆
      (univ : Finset (Fin t)).biUnion (fun c => ((Xc (Sc c)).filter (fun W => W.card = 16)).biUnion T) := by
    intro Q hQ
    simp only [qbad, mem_filter] at hQ
    obtain ⟨hQ, c, W, hW, hW16, hWQ⟩ := hQ
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, hT]
    exact ⟨c, W, ⟨hW, hW16⟩, hQ, hWQ⟩
  set D := (N - 16).choose (q - 16) with hD
  have hTW : ∀ W : Finset (Fin N), W.card = 16 → (T W).card ≤ D := fun W hW => by
    have := card_superset_le W q
    rwa [hW, Fintype.card_fin] at this
  have hcard : (qbad q Xc Sc).card ≤ ∑ c : Fin t, (Xc (Sc c)).card * D := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun c _ => ?_))
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ D fun W hW => hTW W (mem_filter.1 hW).2).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hcardR : ((qbad q Xc Sc).card : ℝ) ≤ t * (α * N.choose 16) * D := by
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    refine this.trans ?_
    rw [← sum_mul]
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hD0
    simpa using sum_le_card_nsmul (univ : Finset (Fin t)) (fun c => ((Xc (Sc c)).card : ℝ))
      (α * N.choose 16) (fun c _ => hX c)
  rcases lt_or_ge N q with hNq | hqN
  · have : qbad q Xc Sc = ∅ := by
      ext Q
      simp only [qbad, mem_filter, notMem_empty, iff_false, not_and]
      intro hQ
      have h0 : (univ : Finset (Fin N)).powersetCard q = ∅ :=
        powersetCard_eq_empty.2 (by simpa using hNq)
      rw [h0] at hQ
      exact absurd hQ (notMem_empty _)
    rw [this]; simp; positivity
  -- `C(N,16) C(N-16, q-16) = C(N,q) C(q,16)`.
  have hchoose : (N.choose 16 : ℝ) * D = N.choose q * q.choose 16 := by
    rw [hD]; exact_mod_cast (Nat.choose_mul hq).symm
  have hQpos : (0 : ℝ) < q.choose 16 := by exact_mod_cast Nat.choose_pos hq
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  calc ((qbad q Xc Sc).card : ℝ) ≤ t * (α * N.choose 16) * D := hcardR
    _ = t * α * (N.choose 16 * D) := by ring
    _ = (N.choose q : ℝ) / 4 := by
      rw [hchoose, hα]; field_simp

/-! ## The deterministic sandwich of a bad colouring -/

/-- **Bad colouring ⇒ fingerprint sandwich.**  If `col` is a bad colouring of `G(𝒜)` (no
monochromatic `H`), then there are fingerprints `S_c ∈ 𝒮` and a subfamily `𝒜₀ ⊆ 𝒜` with a
`16`-set `W(Q) ⊆ Q` and a colour set `κ(Q)` for each `Q ∈ 𝒜₀` such that
`S_c = {W(Q) : Q ∈ 𝒜₀, c ∈ κ(Q)}`, `|𝒜₀| ≤ Σ_c |S_c|`, and `𝒜 ⊆ 𝒬_bad(S_1,…,S_t)`. -/
lemma bad_sandwich {n m N t q : ℕ} (ht : 1 ≤ t) (H : SimpleGraph (Fin n))
    (E : Finset (Finset (Fin m))) (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (hshadow : ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : Fin m → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W)
    (hRam : ∀ (Q : Finset (Fin N)), Q.card = q → ∀ col : Sym2 (Fin N) → Fin t,
        ∃ c : Fin t, ∃ M ⊆ Q, M.card = 16 ∧ ∀ u ∈ M, ∀ v ∈ M, u ≠ v → col s(u, v) = c)
    (𝒮 : Finset (Finset (Finset (Fin N))))
    (Xc : Finset (Finset (Fin N)) → Finset (Finset (Fin N)))
    (hcont : ∀ Gr : Finset (Finset (Fin N)), IsUnif 16 Gr → (∀ φ : Fin m → Fin N, ¬ IsEmb E Gr φ) →
        ∃ S ∈ 𝒮, S ⊆ Gr ∧ Gr ⊆ Xc S)
    (𝒜 : Finset (Finset (Fin N))) (h𝒜 : ∀ Q ∈ 𝒜, Q.card = q) (col : Sym2 (Fin N) → Fin t)
    (hbad : ¬ ∃ i : Fin t, ∃ f : Fin n → Fin N, Function.Injective f ∧
        ∀ u v : Fin n, H.Adj u v → (host 𝒜).Adj (f u) (f v) ∧ col s(f u, f v) = i) :
    ∃ (Sc : Fin t → Finset (Finset (Fin N))) (𝒜₀ : Finset (Finset (Fin N)))
      (Wof : Finset (Fin N) → Finset (Fin N)) (κ : Finset (Fin N) → Finset (Fin t)),
      (∀ c, Sc c ∈ 𝒮) ∧ 𝒜₀ ⊆ 𝒜 ∧ (∀ Q ∈ 𝒜₀, Wof Q ⊆ Q ∧ (Wof Q).card = 16) ∧
      (∀ c, Sc c = (𝒜₀.filter (fun Q => c ∈ κ Q)).image Wof) ∧
      𝒜₀.card ≤ ∑ c, (Sc c).card ∧ 𝒜 ⊆ qbad q Xc Sc := by
  classical
  -- Ramsey choice `Q ↦ (c(Q), M(Q))`.
  choose cQ MQ hMQsub hMQcard hMQmono using fun (Q : {Q : Finset (Fin N) // Q.card = q}) =>
    hRam Q.1 Q.2 col
  let c' : Finset (Fin N) → Fin t := fun Q => if h : Q.card = q then cQ ⟨Q, h⟩ else ⟨0, ht⟩
  let M' : Finset (Fin N) → Finset (Fin N) := fun Q => if h : Q.card = q then MQ ⟨Q, h⟩ else ∅
  have hM'sub : ∀ Q ∈ 𝒜, M' Q ⊆ Q := fun Q hQ => by simp [M', h𝒜 Q hQ, hMQsub]
  have hM'card : ∀ Q ∈ 𝒜, (M' Q).card = 16 := fun Q hQ => by simp [M', h𝒜 Q hQ, hMQcard]
  have hM'mono : ∀ Q ∈ 𝒜, ∀ u ∈ M' Q, ∀ v ∈ M' Q, u ≠ v → col s(u, v) = c' Q := by
    intro Q hQ u hu v hv huv
    simp only [M', c', h𝒜 Q hQ, dite_true] at hu hv ⊢
    exact hMQmono _ u hu v hv huv
  -- The colour-`c` Ramsey `16`-graphs `𝓜_c`.
  let 𝓜 : Fin t → Finset (Finset (Fin N)) := fun c => (𝒜.filter (fun Q => c' Q = c)).image M'
  have h𝓜free : ∀ c, ∀ φ : Fin m → Fin N, ¬ IsEmb E (𝓜 c) φ := by
    intro c
    refine mono_free H E ι hι hshadow 𝒜 col hbad c (𝓜 c) fun W hW => ?_
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hW
    obtain ⟨hQ𝒜, rfl⟩ := mem_filter.1 hQ
    exact ⟨⟨Q, hQ𝒜, hM'sub Q hQ𝒜⟩, hM'mono Q hQ𝒜⟩
  have h𝓜unif : ∀ c, IsUnif 16 (𝓜 c) := by
    intro c W hW
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hW
    exact hM'card Q (mem_filter.1 hQ).1
  choose Sc hSc𝒮 hScsub hScX using fun c => hcont (𝓜 c) (h𝓜unif c) (h𝓜free c)
  -- Witnesses `Q(W)` for fingerprint members.
  have hwit : ∀ c, ∀ W ∈ Sc c, ∃ Q ∈ 𝒜, M' Q = W := by
    intro c W hW
    obtain ⟨Q, hQ, hQW⟩ := mem_image.1 (hScsub c hW)
    exact ⟨Q, (mem_filter.1 hQ).1, hQW⟩
  let Sall : Finset (Finset (Fin N)) := univ.biUnion Sc
  have hwit' : ∀ W ∈ Sall, ∃ Q ∈ 𝒜, M' Q = W := by
    intro W hW
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 hW
    exact hwit c W hc
  let Qof : Finset (Fin N) → Finset (Fin N) := fun W =>
    if h : W ∈ Sall then (hwit' W h).choose else ∅
  have hQof : ∀ W ∈ Sall, Qof W ∈ 𝒜 ∧ M' (Qof W) = W := by
    intro W hW
    simp only [Qof, hW, dite_true]
    exact (hwit' W hW).choose_spec
  let 𝒜₀ := Sall.image Qof
  refine ⟨Sc, 𝒜₀, M', fun Q => univ.filter (fun c => M' Q ∈ Sc c), hSc𝒮, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hQ
    exact (hQof W hW).1
  · intro Q hQ
    obtain ⟨W, hW, rfl⟩ := mem_image.1 hQ
    exact ⟨hM'sub _ (hQof W hW).1, hM'card _ (hQof W hW).1⟩
  · intro c
    ext W
    constructor
    · intro hW
      have hWall : W ∈ Sall := mem_biUnion.2 ⟨c, mem_univ _, hW⟩
      refine mem_image.2 ⟨Qof W, mem_filter.2 ⟨mem_image.2 ⟨W, hWall, rfl⟩, ?_⟩,
        (hQof W hWall).2⟩
      simp [(hQof W hWall).2, hW]
    · intro hW
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hW
      simpa using (mem_filter.1 hQ).2
  · calc 𝒜₀.card ≤ Sall.card := card_image_le
      _ ≤ ∑ c, (Sc c).card := card_biUnion_le
  · intro Q hQ
    simp only [qbad, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨h𝒜 Q hQ, c' Q, M' Q, hScX _ ?_, hM'card Q hQ, hM'sub Q hQ⟩
    exact mem_image.2 ⟨Q, mem_filter.2 ⟨hQ, rfl⟩, rfl⟩

/-! ## The first-moment and Markov bounds -/

open Classical in
/-- **First-moment bound.**  Union over certificates `(𝒜₀, W, κ)` with `ℓ = |𝒜₀| ≤ B`
(at most `C(M_q, ℓ) (2^t C(q,16))^ℓ` of them), each of weight
`p^ℓ (1-p)^{M_q - |𝒬_bad|} ≤ p^ℓ (1-p)^{M_q - M_q/4}` (`sum_bw_interval`, `qbad_card`). -/
lemma bad_weight {n m N t q : ℕ} (ht : 1 ≤ t) (hq : 16 ≤ q) (H : SimpleGraph (Fin n))
    (E : Finset (Finset (Fin m))) (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (hshadow : ∀ (N : ℕ) (M : Finset (Finset (Fin N))) (φ : Fin m → Fin N), IsEmb E M φ →
        ∀ u v : Fin n, H.Adj u v → ∃ W ∈ M, φ (ι u) ∈ W ∧ φ (ι v) ∈ W)
    (hRam : ∀ (Q : Finset (Fin N)), Q.card = q → ∀ col : Sym2 (Fin N) → Fin t,
        ∃ c : Fin t, ∃ M ⊆ Q, M.card = 16 ∧ ∀ u ∈ M, ∀ v ∈ M, u ≠ v → col s(u, v) = c)
    (𝒮 : Finset (Finset (Finset (Fin N))))
    (Xc : Finset (Finset (Fin N)) → Finset (Finset (Fin N)))
    (hcont : ∀ Gr : Finset (Finset (Fin N)), IsUnif 16 Gr → (∀ φ : Fin m → Fin N, ¬ IsEmb E Gr φ) →
        ∃ S ∈ 𝒮, S ⊆ Gr ∧ Gr ⊆ Xc S)
    (Bfp : ℝ) (hfp : ∀ S ∈ 𝒮, (S.card : ℝ) ≤ Bfp)
    (α : ℝ) (hα : α = 1 / (4 * t * q.choose 16))
    (hXc : ∀ S ∈ 𝒮, ((Xc S).card : ℝ) ≤ α * N.choose 16)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hsum : ∑ ℓ ∈ range (⌊t * Bfp⌋₊ + 1),
        ((N.choose q).choose ℓ : ℝ) * ((2 ^ t * q.choose 16 : ℝ) * p) ^ ℓ *
          (1 - p) ^ (N.choose q - N.choose q / 4) ≤ 1 / 2) :
    ∑ 𝒜 ∈ ((univ : Finset (Fin N)).powersetCard q).powerset.filter
        (fun 𝒜 => ¬ RamseyArrow t (host 𝒜) H),
      bw p ((univ : Finset (Fin N)).powersetCard q) 𝒜 ≤ 1 / 2 := by
  classical
  set S := (univ : Finset (Fin N)).powersetCard q with hS
  have hScard : S.card = N.choose q := by simp [hS]
  set L := ⌊(t : ℝ) * Bfp⌋₊ with hL
  set Ex := N.choose q - N.choose q / 4 with hEx
  have hp0' : (0 : ℝ) ≤ 1 - p := by linarith
  have hp1' : 1 - p ≤ 1 := by linarith
  -- Certificates `(𝒜₀, Q ↦ (W(Q), κ(Q)))` with `𝒜₀ ⊆ S`, `|𝒜₀| ≤ L`.
  let opts : Finset (Fin N) → Finset (Finset (Fin N) × Finset (Fin t)) := fun Q =>
    Q.powersetCard 16 ×ˢ (univ : Finset (Fin t)).powerset
  let Tset := S.powerset.filter (fun A => A.card ≤ L)
  let I := Tset.sigma (fun A₀ => A₀.pi opts)
  let ScOf : (Σ A₀ : Finset (Finset (Fin N)), ∀ Q ∈ A₀, Finset (Fin N) × Finset (Fin t)) →
      Fin t → Finset (Finset (Fin N)) := fun x c =>
    (x.1.attach.filter (fun Q => c ∈ (x.2 Q.1 Q.2).2)).image (fun Q => (x.2 Q.1 Q.2).1)
  let I' := I.filter (fun x => ∀ c, ScOf x c ∈ 𝒮)
  let Intv : (Σ A₀ : Finset (Finset (Fin N)), ∀ Q ∈ A₀, Finset (Fin N) × Finset (Fin t)) →
      Finset (Finset (Finset (Fin N))) := fun x =>
    S.powerset.filter (fun A => x.1 ⊆ A ∧ A ⊆ qbad q Xc (ScOf x))
  -- (1) Every bad realization lies in the interval of some certificate.
  have hcover : S.powerset.filter (fun 𝒜 => ¬ RamseyArrow t (host 𝒜) H) ⊆ I'.biUnion Intv := by
    intro 𝒜 h𝒜
    obtain ⟨h𝒜S, hnot⟩ := mem_filter.1 h𝒜
    simp only [RamseyArrow, not_forall] at hnot
    obtain ⟨col, hcol⟩ := hnot
    have h𝒜q : ∀ Q ∈ 𝒜, Q.card = q := fun Q hQ =>
      (mem_powersetCard.1 (mem_powerset.1 h𝒜S hQ)).2
    obtain ⟨Sc, 𝒜₀, Wof, κ, hSc𝒮, h0sub, hW, hScEq, hcard0, hqb⟩ :=
      bad_sandwich ht H E ι hι hshadow hRam 𝒮 Xc hcont 𝒜 h𝒜q col hcol
    let x0 : (Σ A₀ : Finset (Finset (Fin N)), ∀ Q ∈ A₀, Finset (Fin N) × Finset (Fin t)) :=
      ⟨𝒜₀, fun Q _ => (Wof Q, κ Q)⟩
    have hSc0 : ScOf x0 = Sc := by
      funext c
      rw [hScEq c]
      ext W
      simp only [ScOf, x0, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, h1, h2, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩, fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩⟩
    have hL0 : 𝒜₀.card ≤ L := by
      refine Nat.le_floor ?_
      have h1 : (𝒜₀.card : ℝ) ≤ ∑ c, ((Sc c).card : ℝ) := by exact_mod_cast hcard0
      refine h1.trans ?_
      simpa using sum_le_card_nsmul (univ : Finset (Fin t)) (fun c => ((Sc c).card : ℝ)) Bfp
        (fun c _ => hfp _ (hSc𝒮 c))
    refine mem_biUnion.2 ⟨x0, ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_sigma.2 ⟨?_, ?_⟩, fun c => hSc0 ▸ hSc𝒮 c⟩
      · exact mem_filter.2 ⟨mem_powerset.2 (h0sub.trans (mem_powerset.1 h𝒜S)), hL0⟩
      · refine mem_pi.2 fun Q hQ => ?_
        simp only [opts, x0, mem_product, mem_powersetCard, mem_powerset, subset_univ, and_true]
        exact hW Q hQ
    · refine mem_filter.2 ⟨h𝒜S, h0sub, ?_⟩
      rw [hSc0]; exact hqb
  -- (2) Each certificate interval has weight `≤ p^ℓ (1-p)^{M - M/4}`.
  have hint : ∀ x ∈ I', ∑ A ∈ Intv x, bw p S A ≤ p ^ x.1.card * (1 - p) ^ Ex := by
    intro x hx
    have hx𝒮 := (mem_filter.1 hx).2
    have hqR := qbad_card hq α hα Xc (ScOf x) fun c => hXc _ (hx𝒮 c)
    have hqN : (qbad q Xc (ScOf x)).card ≤ N.choose q / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : ((qbad q Xc (ScOf x)).card : ℝ) * 4 ≤ N.choose q := by linarith
      exact_mod_cast this
    have hqS : qbad q Xc (ScOf x) ⊆ S := filter_subset _ _
    by_cases h0 : x.1 ⊆ qbad q Xc (ScOf x)
    · rw [show Intv x = S.powerset.filter (fun A => x.1 ⊆ A ∧ A ⊆ qbad q Xc (ScOf x)) from rfl,
        sum_bw_interval p S _ _ h0 hqS]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0' hp1' ?_) (pow_nonneg hp0.le _)
      rw [hScard, hEx]; omega
    · have : Intv x = ∅ := by
        refine filter_eq_empty_iff.2 fun A _ hA => h0 (hA.1.trans hA.2)
      rw [this, sum_empty]; positivity
  -- (3) Count certificates.
  have hcount : ∑ x ∈ I, p ^ x.1.card * (1 - p) ^ Ex =
      ∑ ℓ ∈ range (L + 1), ((N.choose q).choose ℓ : ℝ) * ((2 ^ t * q.choose 16 : ℝ) * p) ^ ℓ *
        (1 - p) ^ (N.choose q - N.choose q / 4) := by
    rw [sum_sigma]
    have : ∀ A₀ ∈ Tset, ∑ g ∈ A₀.pi opts, p ^ A₀.card * (1 - p) ^ Ex =
        (fun ℓ : ℕ => ((2 ^ t * q.choose 16 : ℝ) * p) ^ ℓ * (1 - p) ^ Ex) A₀.card := by
      intro A₀ hA₀
      have hA₀S : A₀ ⊆ S := mem_powerset.1 (mem_filter.1 hA₀).1
      rw [sum_const, card_pi, nsmul_eq_mul]
      have hprod : ∏ Q ∈ A₀, (opts Q).card = (q.choose 16 * 2 ^ t) ^ A₀.card := by
        rw [← prod_const]
        refine prod_congr rfl fun Q hQ => ?_
        have hQq : Q.card = q := (mem_powersetCard.1 (hA₀S hQ)).2
        simp [opts, card_product, card_powersetCard, hQq]
      rw [hprod]
      push_cast
      rw [mul_pow]
      ring
    rw [sum_congr rfl this]
    have hreg := sum_powerset_card_le S L
      (fun ℓ : ℕ => ((2 ^ t * q.choose 16 : ℝ) * p) ^ ℓ * (1 - p) ^ Ex)
    refine (Eq.trans ?_ hreg).trans ?_
    · rfl
    rw [hScard]
    refine sum_congr rfl fun ℓ _ => ?_
    ring
  calc _ ≤ ∑ x ∈ I', ∑ A ∈ Intv x, bw p S A :=
        sum_biUnion_le_of_nonneg _ I' Intv _ (fun A => bw_nonneg hp0.le hp1.le S A) hcover
    _ ≤ ∑ x ∈ I', p ^ x.1.card * (1 - p) ^ Ex := sum_le_sum hint
    _ ≤ ∑ x ∈ I, p ^ x.1.card * (1 - p) ^ Ex :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity
    _ ≤ 1 / 2 := by rw [hcount]; exact hsum

/-- **Markov.**  The weight of `{|𝒜| > 4μ}`, `μ = p |S|`, is at most `1/4`. -/
lemma big_weight {β : Type*} [DecidableEq β] (S : Finset β) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hS : S.Nonempty) :
    ∑ A ∈ S.powerset.filter (fun A => 4 * (p * S.card) < A.card), bw p S A ≤ 1 / 4 := by
  have hμ : 0 < p * S.card := mul_pos hp0 (by exact_mod_cast hS.card_pos)
  have key : ∑ A ∈ S.powerset.filter (fun A => 4 * (p * S.card) < A.card), bw p S A * (4 * (p * S.card))
      ≤ ∑ A ∈ S.powerset, bw p S A * A.card := by
    calc _ ≤ ∑ A ∈ S.powerset.filter (fun A => 4 * (p * S.card) < A.card), bw p S A * A.card :=
          sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (mem_filter.1 hA).2.le
            (bw_nonneg hp0.le hp1 S A)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          mul_nonneg (bw_nonneg hp0.le hp1 S A) (Nat.cast_nonneg _)
  rw [← sum_mul, sum_bw_card] at key
  have h4 : 0 < 4 * (p * S.card) := by positivity
  have := (le_div_iff₀ h4).2 key
  calc _ ≤ p * S.card / (4 * (p * S.card)) := this
    _ = 1 / 4 := by field_simp

/-- Some realization is neither bad nor large. -/
lemma exists_good {β : Type*} [DecidableEq β] (S : Finset β) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hS : S.Nonempty) (bad : Finset β → Prop) [DecidablePred bad]
    (hbad : ∑ A ∈ S.powerset.filter bad, bw p S A ≤ 1 / 2) :
    ∃ A ∈ S.powerset, ¬ bad A ∧ (A.card : ℝ) ≤ 4 * (p * S.card) := by
  by_contra hcon
  push Not at hcon
  have hcov : S.powerset ⊆ S.powerset.filter bad ∪
      S.powerset.filter (fun A => 4 * (p * S.card) < A.card) := by
    intro A hA
    by_cases h : bad A
    · exact mem_union_left _ (mem_filter.2 ⟨hA, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hA, hcon A hA h⟩)
  have h1 := sum_bw p S
  have h2 : ∑ A ∈ S.powerset, bw p S A ≤ ∑ A ∈ S.powerset.filter bad ∪
      S.powerset.filter (fun A => 4 * (p * S.card) < A.card), bw p S A :=
    sum_le_sum_of_subset_of_nonneg hcov fun A _ _ => bw_nonneg hp0.le hp1 S A
  have h3 := sum_union_inter (f := bw p S) (s₁ := S.powerset.filter bad)
    (s₂ := S.powerset.filter (fun A => 4 * (p * S.card) < A.card))
  have h4 : 0 ≤ ∑ A ∈ S.powerset.filter bad ∩
      S.powerset.filter (fun A => 4 * (p * S.card) < A.card), bw p S A :=
    sum_nonneg fun A _ => bw_nonneg hp0.le hp1 S A
  have h5 := big_weight S p hp0 hp1 hS
  linarith

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 / Corollary 1.2(1)** (cubic case, scale `s = 6`, single target): every
`n`-vertex graph with maximum degree `≤ 3` has `r̂_t(H) ≤ K n^{16/11} (log n)^2` for `n ≥ n₀`. -/
theorem percolation (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) (t : ℕ) (ht : 2 ≤ t) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ H : SimpleGraph (Fin n), MaxDegLE 3 H →
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
        (G.edgeSet.ncard : ℝ) ≤ K * (n : ℝ) ^ ((16 : ℝ) / 11) * (Real.log n) ^ 2 ∧
        RamseyArrow t G H := by
  classical
  have ht1 : 1 ≤ t := by omega
  obtain ⟨q, hq, hRam⟩ := ramsey_exists t 16 ht1
  set α : ℝ := 1 / (4 * t * q.choose 16) with hαdef
  have hQpos : (0 : ℝ) < q.choose 16 := by exact_mod_cast Nat.choose_pos hq
  have hα : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [hαdef, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ q.choose 16 := by exact_mod_cast Nat.choose_pos hq
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  obtain ⟨C, N₁, hC, hMS⟩ := multiScale hReg hCount hExt hDense 16 3 (by norm_num) (by norm_num) α hα hα1
    (11 / 160) (by norm_num)
  obtain ⟨K, hK, n₀, hpar⟩ := params_exist t q C N₁ ht1 hq hC
  refine ⟨K, hK, max n₀ 1, fun n hn H hH => ?_⟩
  obtain ⟨N, p, hCN, hN₁, hqN, hp0, hp1, hsum, hedge⟩ := hpar n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨m, E, ι, ψ, hm, hι, hpart, hdeg, hdens, hshadow⟩ := lift n H hH
  obtain ⟨𝒮, Xc, hfp, hcont, hXc⟩ := hMS (22 * n) N (by omega) hCN hN₁ m hm E ψ hpart hdeg hdens
  set S := (univ : Finset (Fin N)).powersetCard q with hS
  have hSne : S.Nonempty := powersetCard_nonempty.2 (by simpa using hqN)
  have hbadw := bad_weight (n := n) ht1 hq H E ι hι hshadow (hRam N) 𝒮 Xc hcont _ hfp α hαdef hXc
    p hp0 hp1 (by simpa using hsum)
  obtain ⟨𝒜, h𝒜S, hgood, hcard⟩ := exists_good S p hp0 hp1.le hSne _ hbadw
  refine ⟨N, host 𝒜, ?_, not_not.1 hgood⟩
  have h𝒜q : ∀ Q ∈ 𝒜, Q.card = q := fun Q hQ => (mem_powersetCard.1 (mem_powerset.1 h𝒜S hQ)).2
  have hScard : (S.card : ℝ) = N.choose q := by simp [hS]
  calc ((host 𝒜).edgeSet.ncard : ℝ) ≤ (q.choose 2 : ℝ) * 𝒜.card := host_edges_card 𝒜 h𝒜q
    _ ≤ (q.choose 2 : ℝ) * (4 * (p * N.choose q)) := by
        rw [← hScard]; exact mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
    _ ≤ _ := hedge

end CubicSize
