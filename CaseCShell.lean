module

public import EmbedCaseCAux

@[expose] public section

/-! # CaseCShell: distance shells around `h` in the 2-section of `(∂H)[U]`

Case (c) of Proposition 3.1 (Section 3.2 of the source proof) works with the `J_2`-distance
shells around `h` in `J = (∂H)[U]`:

* `distBall H U h k` — vertices at `J_2`-distance `≤ k` from `h` (`B_0 = {h}`);
* `layer H U h k` — vertices at distance exactly `k` (`L_1 = V(𝒩_h)`, `L_3 = V(𝒩_h^*)`);
* `pairSet = V(𝒩_h) ∪ V(𝒩_h^*)`, `fSet = V(ℱ)` (distances `1, 2, 3`);
* `U ∖ B_1 = V(J_h^-)`, `U ∖ B_2 = V(J_h^*)`, `U ∖ B_3 = V(J_h')`.

Main facts: `nbrSet_eq_layer_one`, the size bounds `card_layer_le` (`|L_k| ≤ Δ_cx^k` with
`Δ_cx = Δ 2^r`), nonemptiness of `L_1, L_2, L_3` when `|𝒞| ≥ Δ_cx^5` (`layer_nonempty`),
and `face_distBall` (a face of `J` never spans distances differing by `≥ 2`).
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-! ## Balls and layers -/

/-- `B_k`: the vertices at `J_2`-distance `≤ k` from `h` in the 2-section of `(∂H)[U]`. -/
noncomputable def distBall (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    ℕ → Finset (Fin m)
  | 0 => {h}
  | k + 1 => by
    classical
    exact distBall H U h k ∪ U.filter (fun y => ∃ x ∈ distBall H U h k, adj2 H U x y)

/-- `L_k = B_k ∖ B_{k-1}` (`L_0 = {h}`): the vertices at distance exactly `k`. -/
noncomputable def layer (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    ℕ → Finset (Fin m)
  | 0 => {h}
  | k + 1 => distBall H U h (k + 1) \ distBall H U h k

/-- `V(𝒩_h) ∪ V(𝒩_h^*)`. -/
noncomputable abbrev pairSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    Finset (Fin m) :=
  nbrSet H U h ∪ layer H U h 3

/-- `V(ℱ) = B_3 ∖ {h}` (distances `1, 2, 3`). -/
noncomputable abbrev fSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    Finset (Fin m) :=
  distBall H U h 3 \ {h}

/-- Membership in `B_{k+1}`: either in `B_k`, or a vertex of `U` adjacent to a vertex of `B_k`. -/
private lemma mem_distBall_succ (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) (y : Fin m) :
    y ∈ distBall H U h (k + 1) ↔
      y ∈ distBall H U h k ∨ (y ∈ U ∧ ∃ x ∈ distBall H U h k, adj2 H U x y) := by
  simp only [distBall, Finset.mem_union, Finset.mem_filter]

private lemma mem_distBall_zero (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (y : Fin m) : y ∈ distBall H U h 0 ↔ y = h := by
  simp only [distBall, Finset.mem_singleton]

private lemma mem_layer_succ (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) (y : Fin m) :
    y ∈ layer H U h (k + 1) ↔ y ∈ distBall H U h (k + 1) ∧ y ∉ distBall H U h k := by
  simp only [layer, Finset.mem_sdiff]

private lemma distBall_succ_sub (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) : distBall H U h k ⊆ distBall H U h (k + 1) := fun y hy =>
  (mem_distBall_succ H U h k y).2 (Or.inl hy)

lemma distBall_mono (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    {k l : ℕ} (hkl : k ≤ l) : distBall H U h k ⊆ distBall H U h l := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih => exact ih.trans (distBall_succ_sub H U h l)

lemma self_mem_distBall (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) : h ∈ distBall H U h k :=
  distBall_mono H U h (Nat.zero_le k) ((mem_distBall_zero H U h h).2 rfl)

lemma distBall_subset (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (k : ℕ) : distBall H U h k ⊆ U := by
  induction k with
  | zero => intro y hy; rw [(mem_distBall_zero H U h y).1 hy]; exact hh
  | succ k ih =>
    intro y hy
    rcases (mem_distBall_succ H U h k y).1 hy with hy | ⟨hy, _⟩
    · exact ih hy
    · exact hy

lemma layer_succ_subset (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) : layer H U h (k + 1) ⊆ U.erase h := by
  intro y hy
  rw [mem_layer_succ] at hy
  obtain ⟨hy1, hy2⟩ := hy
  rcases (mem_distBall_succ H U h k y).1 hy1 with hy | ⟨hyU, _⟩
  · exact absurd hy hy2
  · refine Finset.mem_erase.2 ⟨?_, hyU⟩
    rintro rfl
    exact hy2 (self_mem_distBall H U _ k)

lemma nbrSet_eq_layer_one (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    nbrSet H U h = layer H U h 1 := by
  ext y
  simp only [mem_layer_succ, mem_distBall_succ, mem_distBall_zero, nbrSet, Finset.mem_filter,
    Finset.mem_erase, exists_eq_left]
  constructor
  · rintro ⟨⟨hne, hyU⟩, hadj⟩
    exact ⟨Or.inr ⟨hyU, hadj⟩, hne⟩
  · rintro ⟨hy | ⟨hyU, hadj⟩, hne⟩
    · exact absurd hy hne
    · exact ⟨⟨hne, hyU⟩, hadj⟩

private lemma layer_one_sub (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    layer H U h 1 ⊆ distBall H U h 1 := fun y hy => ((mem_layer_succ H U h 0 y).1 hy).1

lemma pairSet_subset_fSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    pairSet H U h ⊆ fSet H U h := by
  intro y hy
  rw [Finset.mem_union, nbrSet_eq_layer_one] at hy
  rw [Finset.mem_sdiff, Finset.mem_singleton]
  rcases hy with hy | hy
  · have h1 := (mem_layer_succ H U h 0 y).1 hy
    refine ⟨distBall_mono H U h (by norm_num) h1.1, ?_⟩
    rintro rfl; exact h1.2 ((mem_distBall_zero H U _ _).2 rfl)
  · have h1 := (mem_layer_succ H U h 2 y).1 hy
    refine ⟨h1.1, ?_⟩
    rintro rfl; exact h1.2 (self_mem_distBall H U _ 2)

lemma layer_three_subset_star (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    layer H U h 3 ⊆ U \ distBall H U h 2 := by
  intro y hy
  exact Finset.mem_sdiff.2 ⟨(Finset.mem_erase.1 (layer_succ_subset H U h 2 hy)).2,
    ((mem_layer_succ H U h 2 y).1 hy).2⟩

lemma star_subset_erase (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) : U \ distBall H U h k ⊆ U.erase h := by
  intro y hy
  rw [Finset.mem_sdiff] at hy
  refine Finset.mem_erase.2 ⟨?_, hy.1⟩
  rintro rfl; exact hy.2 (self_mem_distBall H U _ k)

lemma disjoint_nbrSet_layer_three (H : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (h : Fin m) : Disjoint (nbrSet H U h) (layer H U h 3) := by
  rw [nbrSet_eq_layer_one, Finset.disjoint_left]
  intro y h1 h3
  exact ((mem_layer_succ H U h 2 y).1 h3).2
    (distBall_mono H U h (by norm_num) (layer_one_sub H U h h1))

/-! ## Cardinalities -/

/-- In the 2-section of `(∂H)[U]` every vertex has at most `(r-1) Δ ≤ Δ 2^r` neighbours. -/
lemma card_adj2_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (x : Fin m) :
    (U.filter (fun y => adj2 H U x y)).card ≤ Δ * 2 ^ r := by
  have hsub : U.filter (fun y => adj2 H U x y) ⊆ (H.filter (fun e => x ∈ e)).biUnion id := by
    intro y hy
    obtain ⟨-, -, -, -, e, he, hxe, hye⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩, hye⟩
  calc (U.filter (fun y => adj2 H U x y)).card
      ≤ ((H.filter (fun e => x ∈ e)).biUnion id).card := Finset.card_le_card hsub
    _ ≤ (H.filter (fun e => x ∈ e)).card * r :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun e he =>
          (hψ e (Finset.mem_filter.1 he).1).1.le)
    _ ≤ Δ * 2 ^ r := Nat.mul_le_mul (hdeg x) Nat.lt_two_pow_self.le

private lemma layer_succ_sub_biUnion (H : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (h : Fin m) (k : ℕ) :
    layer H U h (k + 1) ⊆ (layer H U h k).biUnion (fun x => U.filter (fun y => adj2 H U x y)) := by
  intro y hy
  have hy' := (mem_layer_succ H U h k y).1 hy
  rcases (mem_distBall_succ H U h k y).1 hy'.1 with hb | ⟨hyU, x, hx, hadj⟩
  · exact absurd hb hy'.2
  refine Finset.mem_biUnion.2 ⟨x, ?_, Finset.mem_filter.2 ⟨hyU, hadj⟩⟩
  cases k with
  | zero => rw [(mem_distBall_zero H U h x).1 hx]; simp [layer]
  | succ k =>
    refine (mem_layer_succ H U h k x).2 ⟨hx, fun hxk => hy'.2 ?_⟩
    exact (mem_distBall_succ H U h k y).2 (Or.inr ⟨hyU, x, hxk, hadj⟩)

lemma card_layer_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (h : Fin m) (k : ℕ) :
    (layer H U h k).card ≤ (Δ * 2 ^ r) ^ k := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    calc (layer H U h (k + 1)).card
        ≤ ((layer H U h k).biUnion (fun x => U.filter (fun y => adj2 H U x y))).card :=
          Finset.card_le_card (layer_succ_sub_biUnion H U h k)
      _ ≤ (layer H U h k).card * (Δ * 2 ^ r) :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => card_adj2_le hψ hdeg U x)
      _ ≤ (Δ * 2 ^ r) ^ k * (Δ * 2 ^ r) := Nat.mul_le_mul_right _ ih
      _ = (Δ * 2 ^ r) ^ (k + 1) := (pow_succ _ _).symm

/-- `|V(𝒩_h) ∪ V(𝒩_h^*)| = |V(𝒩_h)| + |V(𝒩_h^*)|`. -/
lemma card_pairSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    (pairSet H U h).card = (nbrSet H U h).card + (layer H U h 3).card :=
  Finset.card_union_of_disjoint (disjoint_nbrSet_layer_three H U h)

/-- Shell decomposition: `B_3 ∖ {h} = (L_1 ∪ L_3) ∪ L_2` and `L_2` is disjoint from `L_1 ∪ L_3`. -/
private lemma fSet_eq (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    fSet H U h = pairSet H U h ∪ layer H U h 2 ∧ Disjoint (pairSet H U h) (layer H U h 2) := by
  have m01 := distBall_succ_sub H U h 0
  have m12 := distBall_succ_sub H U h 1
  have m23 := distBall_succ_sub H U h 2
  have h0 := (mem_distBall_zero H U h h).2 rfl
  constructor
  · ext y
    simp only [fSet, pairSet, nbrSet_eq_layer_one, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton, mem_layer_succ]
    have e0 := mem_distBall_zero H U h y
    have a1 := @m01 y; have a2 := @m12 y; have a3 := @m23 y
    constructor
    · rintro ⟨hy3, hyh⟩
      have : y ∉ distBall H U h 0 := fun hh => hyh (e0.1 hh)
      by_cases b1 : y ∈ distBall H U h 1
      · exact Or.inl (Or.inl ⟨b1, this⟩)
      by_cases b2 : y ∈ distBall H U h 2
      · exact Or.inr ⟨b2, b1⟩
      · exact Or.inl (Or.inr ⟨hy3, b2⟩)
    · rintro ((⟨b1, b0⟩ | ⟨b3, b2⟩) | ⟨b2, b1⟩)
      · exact ⟨a3 (a2 b1), fun e => b0 (e0.2 e)⟩
      · exact ⟨b3, fun e => b2 (by subst e; exact m12 (m01 h0))⟩
      · exact ⟨a3 b2, fun e => b1 (by subst e; exact m01 h0)⟩
  · rw [Finset.disjoint_left]
    intro y hy h2
    rw [mem_layer_succ] at h2
    simp only [pairSet, nbrSet_eq_layer_one, Finset.mem_union, mem_layer_succ] at hy
    rcases hy with ⟨b1, _⟩ | ⟨_, b2⟩
    · exact h2.2 b1
    · exact b2 h2.1

/-- `|V(ℱ)| = |V(𝒩_h) ∪ V(𝒩_h^*)| + |L_2|`. -/
lemma card_fSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    (fSet H U h).card = (pairSet H U h).card + (layer H U h 2).card := by
  obtain ⟨he, hd⟩ := fSet_eq H U h
  rw [he]; exact Finset.card_union_of_disjoint hd

/-- `|V(ℱ)| ≤ 2 Δ_cx^3`. -/
lemma card_fSet_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (hΔ : 2 ≤ Δ) (U : Finset (Fin m)) (h : Fin m) :
    (fSet H U h).card ≤ 2 * (Δ * 2 ^ r) ^ 3 := by
  rw [card_fSet, card_pairSet, nbrSet_eq_layer_one]
  have l1 := card_layer_le hψ hdeg U h 1
  have l2 := card_layer_le hψ hdeg U h 2
  have l3 := card_layer_le hψ hdeg U h 3
  have hD : 2 ≤ Δ * 2 ^ r := le_trans hΔ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))
  generalize Δ * 2 ^ r = D at *
  simp only [pow_one] at l1
  have : D + D ^ 2 ≤ D ^ 3 := by nlinarith
  omega

/-- `|U ∖ B_k| + |B_k ∖ {h}| = |U ∖ {h}|`. -/
lemma card_star_add (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) (k : ℕ) :
    (U \ distBall H U h k).card + (distBall H U h k \ {h}).card = (U.erase h).card := by
  have hB := distBall_subset H hh k
  have hhB := self_mem_distBall H U h k
  rw [Finset.card_sdiff_of_subset hB, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hhB),
    Finset.card_erase_of_mem hh, Finset.card_singleton]
  have h1 := Finset.card_le_card hB
  have h2 := Finset.card_pos.2 ⟨h, hhB⟩
  omega

lemma distBall_one_sdiff (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    distBall H U h 1 \ {h} = nbrSet H U h := by
  rw [nbrSet_eq_layer_one]; rfl

/-- `B_2 ∖ {h} = V(ℱ) ∖ L_3`, so `|B_2 ∖ {h}| = |V(ℱ)| - |L_3|`. -/
lemma card_distBall_two_sdiff (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    (distBall H U h 2 \ {h}).card = (fSet H U h).card - (layer H U h 3).card := by
  have heq : fSet H U h = (distBall H U h 2 \ {h}) ∪ layer H U h 3 := by
    ext y
    simp only [fSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, mem_layer_succ]
    have h23 := @distBall_succ_sub m H U h 2 y
    constructor
    · rintro ⟨hy3, hyh⟩
      by_cases b2 : y ∈ distBall H U h 2
      · exact Or.inl ⟨b2, hyh⟩
      · exact Or.inr ⟨hy3, b2⟩
    · rintro (⟨b2, hyh⟩ | ⟨b3, b2⟩)
      · exact ⟨h23 b2, hyh⟩
      · exact ⟨b3, fun e => b2 (e ▸ self_mem_distBall H U h 2)⟩
  have hd : Disjoint (distBall H U h 2 \ {h}) (layer H U h 3) := by
    rw [Finset.disjoint_left]
    intro y hy h3
    exact ((mem_layer_succ H U h 2 y).1 h3).2 (Finset.mem_sdiff.1 hy).1
  rw [heq, Finset.card_union_of_disjoint hd]
  omega

private lemma card_distBall_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (h : Fin m) (k : ℕ) :
    (distBall H U h (k + 1)).card ≤
      (distBall H U h k).card + (Δ * 2 ^ r) ^ (k + 1) := by
  have hsub : distBall H U h (k + 1) ⊆ distBall H U h k ∪ layer H U h (k + 1) := by
    intro y hy
    by_cases b : y ∈ distBall H U h k
    · exact Finset.mem_union.2 (Or.inl b)
    · exact Finset.mem_union.2 (Or.inr ((mem_layer_succ H U h k y).2 ⟨hy, b⟩))
  calc _ ≤ (distBall H U h k ∪ layer H U h (k + 1)).card := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (card_layer_le hψ hdeg U h (k + 1)) _)

/-- If `L_{j+1} = ∅` then `B_j` is closed under `J_2`-adjacency, so it contains the component. -/
private lemma compOf_subset_of_layer_empty (H : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (h : Fin m) (j : ℕ) (hL : layer H U h (j + 1) = ∅) :
    compOf H U h ⊆ distBall H U h j := by
  intro y hy
  have hrel : Relation.ReflTransGen (adj2 H U) h y := by
    unfold compOf at hy; exact (Finset.mem_filter.1 hy).2
  clear hy
  induction hrel with
  | refl => exact self_mem_distBall H U h j
  | @tail b c _ hab hb =>
    have hc : c ∈ distBall H U h (j + 1) :=
      (mem_distBall_succ H U h j c).2 (Or.inr ⟨hab.2.1, b, hb, hab⟩)
    by_contra hcj
    have : c ∈ layer H U h (j + 1) := (mem_layer_succ H U h j c).2 ⟨hc, hcj⟩
    rw [hL] at this; simp at this

/-- If the component of `h` has `≥ Δ_cx^5` vertices then `L_1, L_2, L_3` are nonempty. -/
lemma layer_nonempty {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (hΔ : 2 ≤ Δ) (U : Finset (Fin m)) (h : Fin m)
    (hC : (Δ * 2 ^ r) ^ 5 ≤ (compOf H U h).card) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (layer H U h k).Nonempty := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hL
  have hsub := Finset.card_le_card (compOf_subset_of_layer_empty H U h j hL)
  have hj2 : (distBall H U h j).card ≤ (distBall H U h 2).card :=
    Finset.card_le_card (distBall_mono H U h (by omega))
  have b0 : (distBall H U h 0).card = 1 := by simp [distBall]
  have b1 := card_distBall_le hψ hdeg U h 0
  have b2 := card_distBall_le hψ hdeg U h 1
  have hD : 2 ≤ Δ * 2 ^ r := le_trans hΔ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))
  simp only [zero_add, Nat.reduceAdd, pow_one] at b1 b2
  generalize Δ * 2 ^ r = D at *
  have : 1 + D + D ^ 2 < D ^ 5 := by
    have h3 : D ^ 5 = D ^ 3 * D ^ 2 := by ring
    have h4 : 8 ≤ D ^ 3 := by nlinarith
    nlinarith
  omega

/-! ## Faces do not skip layers -/

/-- A face of `(∂H)[U]` (level `i ≥ 2`) meeting `B_k` lies in `B_{k+1}`. -/
lemma face_distBall {H : Finset (Finset (Fin m))} {U : Finset (Fin m)} {h : Fin m} {i : ℕ}
    (hi : 2 ≤ i) {S : Finset (Fin m)} (hS : S ∈ bdry H i) (hSU : S ⊆ U) {x : Fin m}
    (hxS : x ∈ S) {k : ℕ} (hx : x ∈ distBall H U h k) : S ⊆ distBall H U h (k + 1) := by
  have hi1 : i ≠ 1 := by omega
  simp only [bdry, hi1, ite_false, Set.mem_ofPred_eq] at hS
  obtain ⟨-, e, he, hSe⟩ := hS
  intro y hy
  by_cases hxy : x = y
  · subst hxy; exact distBall_succ_sub H U h k hx
  · exact (mem_distBall_succ H U h k y).2
      (Or.inr ⟨hSU hy, x, hx, hSU hxS, hSU hy, hxy, e, he, hSe hxS, hSe hy⟩)

end CubicSize
