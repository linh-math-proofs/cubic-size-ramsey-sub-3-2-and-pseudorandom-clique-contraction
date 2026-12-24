module

public import CaseCShell

@[expose] public section

/-! # CaseCShellEdges: edge-count identities for the shells of Case (c)

Section 3.2 of the source proof, Case (c).  Writing `e_i(S) = edgesIn (bdry H) i S` for the
number of `i`-faces of `∂H` inside `S` (`2 ≤ i ≤ r`), `U' = U ∖ {h}` and `Δ_cx = Δ 2^r`:

* `faces_through_le`: at most `Δ_cx` `i`-faces of `∂H` contain a given vertex;
* `edgesIn_le_card_mul`: `e_i(S) ≤ |S| Δ_cx`;
* `edgesIn_ball_sub` (E1): `e_i(V(ℬ)) - e_i(V(𝒩_h)) = e_i(U) - e_i(U')`;
* `edgesIn_pairSet` (E2): `e_i(𝒩_h ∪ 𝒩_h^*) = e_i(𝒩_h) + e_i(𝒩_h^*)`;
* `edgesIn_star_sub` (E3): `e_i(U') - e_i(V(J_h^*)) = e_i(ℱ) - e_i(𝒩_h^*)`;
* `edgesIn_top_fSet_le` (E4): `e_r(ℱ) - e_r(𝒩_h) - e_r(𝒩_h^*) ≤ Δ_cx^3`;
* `edgesIn_prime_sub_le` (E5): `e_i(U') - e_i(V(J_h')) ≤ 2 Δ_cx^4`;
* `edgesIn_minus_sub_le` (E6): `e_i(U') - e_i(V(J_h^-)) ≤ Δ_cx^2`;
* `edgesIn_pair_add_prime_le` (E7): `e_i(𝒩_h ∪ 𝒩_h^*) + e_i(V(J_h')) ≤ e_i(U')`;
* `edgesIn_nbr_add_minus_le` (E8): `e_i(𝒩_h) + e_i(V(J_h^-)) ≤ e_i(U')`.
-/

namespace CubicSize

open Finset Classical

variable {N m r : ℕ}

/-! ## Private counting helpers -/

private lemma bdry_nonempty' {H : Finset (Finset (Fin m))} {i : ℕ} (hi : 1 ≤ i)
    {e : Finset (Fin m)} (he : e ∈ bdry H i) : e.Nonempty := by
  unfold bdry at he
  split_ifs at he with h1
  · exact Finset.card_pos.mp (by rw [he]; omega)
  · exact Finset.card_pos.mp (by rw [he.1]; omega)

private lemma edgesIn_mono' (K : ℕ → Set (Finset (Fin m))) (i : ℕ) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) : edgesIn K i A ≤ edgesIn K i B := by
  unfold edgesIn
  exact Set.ncard_le_ncard (fun e he => ⟨he.1, he.2.trans hAB⟩) (Set.toFinite _)

private lemma edgesIn_sub' (K : ℕ → Set (Finset (Fin m))) (i : ℕ) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) :
    edgesIn K i B - edgesIn K i A = {e | e ∈ K i ∧ e ⊆ B ∧ ¬ e ⊆ A}.ncard := by
  unfold edgesIn
  have hsub : {e | e ∈ K i ∧ e ⊆ A} ⊆ {e | e ∈ K i ∧ e ⊆ B} :=
    fun e he => ⟨he.1, he.2.trans hAB⟩
  rw [← Set.ncard_sdiff hsub (Set.toFinite _)]
  congr 1
  ext e
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  tauto

/-- Union bound: a family each of whose members is witnessed by a point of `A`. -/
private lemma ncard_le_card_mul_of_cover {P : Finset (Fin m) → Prop} (A : Finset (Fin m))
    (Q : Fin m → Finset (Fin m) → Prop) (hcov : ∀ S, P S → ∃ x ∈ A, Q x S) (B : ℕ)
    (hB : ∀ x ∈ A, {S | Q x S}.ncard ≤ B) : {S | P S}.ncard ≤ A.card * B := by
  let F : Fin m → Finset (Finset (Fin m)) := fun x => Finset.univ.filter (Q x)
  have hF : ∀ x, ({S | Q x S} : Set (Finset (Fin m))) = ↑(F x) := fun x => by
    ext S; simp [F]
  have hsub : {S | P S} ⊆ (↑(A.biUnion F) : Set (Finset (Fin m))) := by
    intro S hS
    obtain ⟨x, hx, hQ⟩ := hcov S hS
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨x, hx, by simp [F, hQ]⟩
  calc {S | P S}.ncard ≤ (↑(A.biUnion F) : Set (Finset (Fin m))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (A.biUnion F).card := Set.ncard_coe_finset _
    _ ≤ ∑ x ∈ A, (F x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, B := Finset.sum_le_sum fun x hx => by
        have := hB x hx
        rw [hF, Set.ncard_coe_finset] at this
        exact this
    _ = A.card * B := by rw [Finset.sum_const, smul_eq_mul]

/-- Disjoint vertex sets carry disjoint face families (faces are nonempty). -/
private lemma add_le_union {H : Finset (Finset (Fin m))} {i : ℕ} (hi : 1 ≤ i)
    {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    edgesIn (bdry H) i A + edgesIn (bdry H) i B ≤ edgesIn (bdry H) i (A ∪ B) := by
  unfold edgesIn
  have hdisj : Disjoint {e | e ∈ bdry H i ∧ e ⊆ A} {e | e ∈ bdry H i ∧ e ⊆ B} := by
    rw [Set.disjoint_left]
    rintro e ⟨he, hA⟩ ⟨-, hB⟩
    obtain ⟨x, hx⟩ := bdry_nonempty' hi he
    exact Finset.disjoint_left.mp hAB (hA hx) (hB hx)
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  refine Set.ncard_le_ncard (fun e he => ?_) (Set.toFinite _)
  rcases he with ⟨he, h'⟩ | ⟨he, h'⟩
  · exact ⟨he, h'.trans Finset.subset_union_left⟩
  · exact ⟨he, h'.trans Finset.subset_union_right⟩

private lemma add_le_of_disjoint {H : Finset (Finset (Fin m))} {i : ℕ} (hi : 1 ≤ i)
    {A B C : Finset (Fin m)} (hAB : Disjoint A B) (hA : A ⊆ C) (hB : B ⊆ C) :
    edgesIn (bdry H) i A + edgesIn (bdry H) i B ≤ edgesIn (bdry H) i C :=
  (add_le_union hi hAB).trans (edgesIn_mono' _ _ (Finset.union_subset hA hB))

private lemma union_le_add {K : ℕ → Set (Finset (Fin m))} {i : ℕ} {A B : Finset (Fin m)}
    (hsplit : ∀ e ∈ K i, e ⊆ A ∪ B → e ⊆ A ∨ e ⊆ B) :
    edgesIn K i (A ∪ B) ≤ edgesIn K i A + edgesIn K i B := by
  unfold edgesIn
  refine (Set.ncard_le_ncard (t := {e | e ∈ K i ∧ e ⊆ A} ∪ {e | e ∈ K i ∧ e ⊆ B}) ?_
    ((Set.toFinite _).union (Set.toFinite _))).trans (Set.ncard_union_le _ _)
  rintro e ⟨he, hAB⟩
  rcases hsplit e he hAB with h' | h'
  · exact Or.inl ⟨he, h'⟩
  · exact Or.inr ⟨he, h'⟩

private lemma layer_succ_eq (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    (k : ℕ) : layer H U h (k + 1) = distBall H U h (k + 1) \ distBall H U h k := rfl

private lemma nbrSet_subset_B1 (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m) :
    nbrSet H U h ⊆ distBall H U h 1 := by
  rw [nbrSet_eq_layer_one, layer_succ_eq]
  exact Finset.sdiff_subset

/-! ## Faces through a vertex -/

/-- At most `Δ C(r-1, i-1) ≤ Δ 2^r` faces of level `i ≥ 2` of `∂H` contain a given vertex. -/
lemma faces_through_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) {i : ℕ} (hi : 2 ≤ i) (v : Fin m) :
    {S : Finset (Fin m) | S ∈ bdry H i ∧ v ∈ S}.ncard ≤ Δ * 2 ^ r := by
  have h1 := bdry_through_le hψ hdeg Finset.univ v hi
  have heq : {S : Finset (Fin m) | S ∈ bdry H i ∧ v ∈ S} =
      {e | e ∈ bdry H i ∧ e ⊆ Finset.univ ∧ v ∈ e} := by
    ext S; simp
  rw [heq]
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

/-- `e_i(B) - e_i(A) ≤ |T| Δ_cx` when every face inside `B` but not inside `A` meets `T`. -/
private lemma sub_le_of_meet {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) {i : ℕ} (hi : 2 ≤ i) {A B T : Finset (Fin m)}
    (hAB : A ⊆ B) (hmeet : ∀ e ∈ bdry H i, e ⊆ B → ¬ e ⊆ A → ∃ x ∈ T, x ∈ e) :
    edgesIn (bdry H) i B - edgesIn (bdry H) i A ≤ T.card * (Δ * 2 ^ r) := by
  rw [edgesIn_sub' _ _ hAB]
  exact ncard_le_card_mul_of_cover T (fun x S => S ∈ bdry H i ∧ x ∈ S)
    (fun S hS => by
      obtain ⟨x, hx, hxS⟩ := hmeet S hS.1 hS.2.1 hS.2.2
      exact ⟨x, hx, hS.1, hxS⟩) _
    (fun x _ => faces_through_le hψ hdeg hi x)

/-- `e_i(S) ≤ |S| Δ_cx` for `i ≥ 2`. -/
lemma edgesIn_le_card_mul {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) {i : ℕ} (hi : 2 ≤ i) (S : Finset (Fin m)) :
    edgesIn (bdry H) i S ≤ S.card * (Δ * 2 ^ r) := by
  have h := sub_le_of_meet hψ hdeg hi (A := ∅) (B := S) (T := S) (Finset.empty_subset _)
    (fun e he heS hne => by
      obtain ⟨x, hx⟩ := bdry_nonempty' (by omega) he
      exact ⟨x, heS hx, hx⟩)
  have h0 : edgesIn (bdry H) i ∅ = 0 := by
    unfold edgesIn
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext e
    simp only [Set.mem_ofPred_eq, Finset.subset_empty, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro he rfl
    exact Finset.not_nonempty_empty (bdry_nonempty' (by omega) he)
  omega

/-! ## (E1)–(E3): exact identities -/

/-- (E1) `e_i(V(ℬ)) - e_i(V(𝒩_h)) = e_i(U) - e_i(U ∖ {h})` for `i ≥ 2`. -/
lemma edgesIn_ball_sub (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) {i : ℕ} (hi : 2 ≤ i) :
    edgesIn (bdry H) i (ballSet H U h) - edgesIn (bdry H) i (nbrSet H U h) =
      edgesIn (bdry H) i U - edgesIn (bdry H) i (U.erase h) := by
  rw [edgesIn_sub' _ _ (nbrSet_subset_ball H U h), edgesIn_sub' _ _ (Finset.erase_subset h U)]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, heB, heN⟩
    obtain ⟨x, hxe, hxN⟩ := Finset.not_subset.mp heN
    have hxh : x = h := by
      rcases Finset.mem_insert.mp (heB hxe) with hx | hx
      · exact hx
      · exact absurd hx hxN
    subst hxh
    exact ⟨he, heB.trans (ballSet_subset H U x hh),
      fun hsub => Finset.notMem_erase x U (hsub hxe)⟩
  · rintro ⟨he, heU, heE⟩
    obtain ⟨x, hxe, hxE⟩ := Finset.not_subset.mp heE
    have hxh : x = h := by
      by_contra hne
      exact hxE (Finset.mem_erase.mpr ⟨hne, heU hxe⟩)
    subst hxh
    exact ⟨he, face_subset_ball hi he heU hxe,
      fun hsub => h_not_mem_nbrSet H U x (hsub hxe)⟩

/-- (E2) No face spans `L_1` and `L_3`. -/
lemma edgesIn_pairSet (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    {i : ℕ} (hi : 2 ≤ i) :
    edgesIn (bdry H) i (pairSet H U h) =
      edgesIn (bdry H) i (nbrSet H U h) + edgesIn (bdry H) i (layer H U h 3) := by
  refine le_antisymm (union_le_add fun e he heS => ?_)
    (add_le_union (by omega) (disjoint_nbrSet_layer_three H U h))
  have hPU : nbrSet H U h ∪ layer H U h 3 ⊆ U :=
    (Finset.union_subset (nbrSet_subset_erase H U h) (layer_succ_subset H U h 2)).trans
      (Finset.erase_subset h U)
  by_cases hx : ∃ x ∈ e, x ∈ nbrSet H U h
  · obtain ⟨x, hxe, hxN⟩ := hx
    have hB2 := face_distBall hi he (heS.trans hPU) hxe (nbrSet_subset_B1 H U h hxN)
    left
    intro y hy
    rcases Finset.mem_union.mp (heS hy) with hyN | hyL
    · exact hyN
    · rw [layer_succ_eq] at hyL
      exact absurd (hB2 hy) (Finset.mem_sdiff.mp hyL).2
  · push Not at hx
    right
    intro y hy
    rcases Finset.mem_union.mp (heS hy) with hyN | hyL
    · exact absurd hyN (hx y hy)
    · exact hyL

/-- (E3) `e_i(U') - e_i(V(J_h^*)) = e_i(ℱ) - e_i(𝒩_h^*)`. -/
lemma edgesIn_star_sub (H : Finset (Finset (Fin m))) {U : Finset (Fin m)} {h : Fin m}
    (hh : h ∈ U) {i : ℕ} (hi : 2 ≤ i) :
    edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 2) =
      edgesIn (bdry H) i (fSet H U h) - edgesIn (bdry H) i (layer H U h 3) := by
  have hL3F : layer H U h 3 ⊆ fSet H U h :=
    Finset.subset_union_right.trans (pairSet_subset_fSet H U h)
  have hFU : fSet H U h ⊆ U.erase h := fun x hx => by
    obtain ⟨hxB, hxh⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun h' => hxh (Finset.mem_singleton.mpr h'),
      distBall_subset H hh 3 hxB⟩
  rw [edgesIn_sub' _ _ (star_subset_erase H U h 2), edgesIn_sub' _ _ hL3F]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, heU, heS⟩
    obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp heS
    have hxU : x ∈ U := Finset.mem_of_mem_erase (heU hxe)
    have hxB : x ∈ distBall H U h 2 := by
      by_contra hn; exact hxS (Finset.mem_sdiff.mpr ⟨hxU, hn⟩)
    have hB3 := face_distBall hi he (heU.trans (Finset.erase_subset h U)) hxe hxB
    refine ⟨he, fun y hy => Finset.mem_sdiff.mpr ⟨hB3 hy, fun hyh => ?_⟩, fun hsub => ?_⟩
    · exact Finset.notMem_erase h U (Finset.mem_singleton.mp hyh ▸ heU hy)
    · have := hsub hxe
      rw [layer_succ_eq] at this
      exact (Finset.mem_sdiff.mp this).2 hxB
  · rintro ⟨he, heF, heL⟩
    obtain ⟨x, hxe, hxL⟩ := Finset.not_subset.mp heL
    have hxB3 : x ∈ distBall H U h 3 := (Finset.mem_sdiff.mp (heF hxe)).1
    have hxB : x ∈ distBall H U h 2 := by
      by_contra hn
      exact hxL (by rw [layer_succ_eq]; exact Finset.mem_sdiff.mpr ⟨hxB3, hn⟩)
    exact ⟨he, heF.trans hFU, fun hsub => (Finset.mem_sdiff.mp (hsub hxe)).2 hxB⟩

/-! ## (E4)–(E6): defect bounds -/

/-- (E4) every `r`-face of `ℱ` outside `𝒩_h ∪ 𝒩_h^*` meets `L_2`. -/
lemma edgesIn_top_fSet_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (hr : 2 ≤ r) (U : Finset (Fin m)) (h : Fin m) :
    edgesIn (bdry H) r (fSet H U h) - edgesIn (bdry H) r (nbrSet H U h) -
      edgesIn (bdry H) r (layer H U h 3) ≤ (Δ * 2 ^ r) ^ 3 := by
  have hE2 := edgesIn_pairSet H U h hr
  have hmain := sub_le_of_meet hψ hdeg hr (T := layer H U h 2) (pairSet_subset_fSet H U h)
    (fun e _ heF heP => by
      obtain ⟨x, hxe, hxP⟩ := Finset.not_subset.mp heP
      refine ⟨x, ?_, hxe⟩
      obtain ⟨hxB3, hxh⟩ := Finset.mem_sdiff.mp (heF hxe)
      have hxN : x ∉ nbrSet H U h := fun hn => hxP (Finset.mem_union_left _ hn)
      have hxL3 : x ∉ layer H U h 3 := fun hn => hxP (Finset.mem_union_right _ hn)
      have hxB2 : x ∈ distBall H U h 2 := by
        by_contra hn
        exact hxL3 (by rw [layer_succ_eq]; exact Finset.mem_sdiff.mpr ⟨hxB3, hn⟩)
      have hxB1 : x ∉ distBall H U h 1 := fun hn => hxN (by
        rw [← distBall_one_sdiff]; exact Finset.mem_sdiff.mpr ⟨hn, hxh⟩)
      rw [layer_succ_eq]
      exact Finset.mem_sdiff.mpr ⟨hxB2, hxB1⟩)
  have hL2 := card_layer_le hψ hdeg U h 2
  have : (layer H U h 2).card * (Δ * 2 ^ r) ≤ (Δ * 2 ^ r) ^ 3 := by
    calc _ ≤ (Δ * 2 ^ r) ^ 2 * (Δ * 2 ^ r) := Nat.mul_le_mul_right _ hL2
      _ = _ := by ring
  omega

/-- (E5) `e_i(U') - e_i(V(J_h')) ≤ 2 Δ_cx^4`. -/
lemma edgesIn_prime_sub_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (hΔ : 2 ≤ Δ) (U : Finset (Fin m)) (h : Fin m)
    {i : ℕ} (hi : 2 ≤ i) :
    edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 3) ≤
      2 * (Δ * 2 ^ r) ^ 4 := by
  have hmain := sub_le_of_meet hψ hdeg hi (T := fSet H U h) (star_subset_erase H U h 3)
    (fun e _ heU heS => by
      obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp heS
      obtain ⟨hxh, hxU⟩ := Finset.mem_erase.mp (heU hxe)
      have hxB : x ∈ distBall H U h 3 := by
        by_contra hn; exact hxS (Finset.mem_sdiff.mpr ⟨hxU, hn⟩)
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxB, fun h' => hxh (Finset.mem_singleton.mp h')⟩, hxe⟩)
  have hF := card_fSet_le hψ hdeg hΔ U h
  have : (fSet H U h).card * (Δ * 2 ^ r) ≤ 2 * (Δ * 2 ^ r) ^ 4 := by
    calc _ ≤ 2 * (Δ * 2 ^ r) ^ 3 * (Δ * 2 ^ r) := Nat.mul_le_mul_right _ hF
      _ = _ := by ring
  omega

/-- (E6) `e_i(U') - e_i(V(J_h^-)) ≤ Δ_cx^2`. -/
lemma edgesIn_minus_sub_le {ψ : Fin m → Fin r} {H : Finset (Finset (Fin m))} {Δ : ℕ}
    (hψ : IsPartite ψ H) (hdeg : HDegLE Δ H) (U : Finset (Fin m)) (h : Fin m)
    {i : ℕ} (hi : 2 ≤ i) :
    edgesIn (bdry H) i (U.erase h) - edgesIn (bdry H) i (U \ distBall H U h 1) ≤
      (Δ * 2 ^ r) ^ 2 := by
  have hmain := sub_le_of_meet hψ hdeg hi (T := nbrSet H U h) (star_subset_erase H U h 1)
    (fun e _ heU heS => by
      obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp heS
      obtain ⟨hxh, hxU⟩ := Finset.mem_erase.mp (heU hxe)
      have hxB : x ∈ distBall H U h 1 := by
        by_contra hn; exact hxS (Finset.mem_sdiff.mpr ⟨hxU, hn⟩)
      refine ⟨x, ?_, hxe⟩
      rw [← distBall_one_sdiff]
      exact Finset.mem_sdiff.mpr ⟨hxB, fun h' => hxh (Finset.mem_singleton.mp h')⟩)
  have hN := card_layer_le hψ hdeg U h 1
  rw [← nbrSet_eq_layer_one, pow_one] at hN
  have : (nbrSet H U h).card * (Δ * 2 ^ r) ≤ (Δ * 2 ^ r) ^ 2 := by
    calc _ ≤ (Δ * 2 ^ r) * (Δ * 2 ^ r) := Nat.mul_le_mul_right _ hN
      _ = _ := by ring
  omega

/-! ## (E7)–(E9): disjoint vertex sets -/

/-- (E7) faces inside `V(𝒩_h) ∪ V(𝒩_h^*)` and faces inside `V(J_h')` are distinct faces of
`J_h`. -/
lemma edgesIn_pair_add_prime_le (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    {i : ℕ} (hi : 1 ≤ i) :
    edgesIn (bdry H) i (pairSet H U h) + edgesIn (bdry H) i (U \ distBall H U h 3) ≤
      edgesIn (bdry H) i (U.erase h) := by
  refine add_le_of_disjoint hi ?_
    (Finset.union_subset (nbrSet_subset_erase H U h) (layer_succ_subset H U h 2))
    (star_subset_erase H U h 3)
  have hPB : pairSet H U h ⊆ distBall H U h 3 :=
    (pairSet_subset_fSet H U h).trans Finset.sdiff_subset
  exact Finset.disjoint_left.mpr fun x hxP hxS => (Finset.mem_sdiff.mp hxS).2 (hPB hxP)

/-- (E8) faces inside `V(𝒩_h)` and faces inside `V(J_h^-)` are distinct faces of `J_h`. -/
lemma edgesIn_nbr_add_minus_le (H : Finset (Finset (Fin m))) (U : Finset (Fin m)) (h : Fin m)
    {i : ℕ} (hi : 1 ≤ i) :
    edgesIn (bdry H) i (nbrSet H U h) + edgesIn (bdry H) i (U \ distBall H U h 1) ≤
      edgesIn (bdry H) i (U.erase h) := by
  refine add_le_of_disjoint hi ?_ (nbrSet_subset_erase H U h) (star_subset_erase H U h 1)
  exact Finset.disjoint_left.mpr fun x hxN hxS =>
    (Finset.mem_sdiff.mp hxS).2 (nbrSet_subset_B1 H U h hxN)

/-- (E9) `e_i(𝒩_h^*) + e_i(V(J_h')) ≤ e_i(V(J_h^*))`, i.e. `V(J_h') ⊆ V(J_h^*)` minus `L_3`. -/
lemma edgesIn_layer_three_add_prime_le (H : Finset (Finset (Fin m))) (U : Finset (Fin m))
    (h : Fin m) {i : ℕ} (hi : 1 ≤ i) :
    edgesIn (bdry H) i (layer H U h 3) + edgesIn (bdry H) i (U \ distBall H U h 3) ≤
      edgesIn (bdry H) i (U \ distBall H U h 2) := by
  refine add_le_of_disjoint hi ?_ (layer_three_subset_star H U h)
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (distBall_mono H U h (by norm_num)))
  refine Finset.disjoint_left.mpr fun x hxL hxS => (Finset.mem_sdiff.mp hxS).2 ?_
  rw [layer_succ_eq] at hxL
  exact (Finset.mem_sdiff.mp hxL).1

end CubicSize
