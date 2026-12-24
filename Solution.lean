module

public import Percolation
public import Exponent

@[expose] public section

/-! # Solution: `r̂_t(H) ≤ n^{3/2 - 1/44}` for every subcubic `H` (conditional on four cited theorems)

Source proof: Theorem 1.1 and Corollary 1.2(1) at scale `s = 6` (`r₀ = 16`, `θ = 11/6`), giving
`r̂_t(H) ≤ K_t n^{16/11} (log n)^2` for every `n`-vertex graph `H` with `Δ(H) ≤ 3`; since
`16/11 < 65/44 = 3/2 - 1/44`, `SubThreeHalves` holds with `c = 1/44`.

Module map:
* `Spec` — the challenge definitions (verbatim); `Prelims` — `r`-graph vocabulary.
* `Lift` — Lemma 2.1 (dense-block merging lift `H ↦ H^(16)`).
* `EmbedDefs`, `Embed` — Section 3.1 notation and Proposition 3.1 (`𝒴`-avoiding embedding).
* `Slice`, `Regularize`, `Supersat` — Theorem 3.2 (regularity cleaning, Hoeffding slicing).
* `CoverWeight`, `CamposCheng`, `MultiScale` — Lemma 4.1, the Campos–Cheng container lemma,
  Theorem 4.2.
* `Ramsey`, `BinomialWeight`, `Percolation` — Section 5 (Ramsey, Lemma 5.1, Theorem 1.1).
* `Exponent` — the exponent comparison.
-/

namespace CubicSize

/-- The truth value of `SubThreeHalves`: it holds. -/
def answer : Bool := true

/-- **Main target**: conditional on the Rödl–Schacht regularity and counting lemmas, the CFKO
extension lemma and the Kohayakawa–Rödl–Skokan dense counting/extension lemmas, every
`n`-vertex graph of maximum degree `3` has `t`-colour size-Ramsey number `≤ n^{3/2 - 1/44}` for
all large `n`. -/
theorem main_target (hReg : RodlSchachtRegularity) (hCount : RodlSchachtCounting)
    (hExt : CFKOExtension) (hDense : KRSDenseCountingExtension) :
    if answer then SubThreeHalves else ¬ SubThreeHalves := by
  simp only [answer, ite_true]
  intro t ht
  obtain ⟨K, -, n₀, hK⟩ := percolation hReg hCount hExt hDense t ht
  obtain ⟨n₁, hn₁⟩ := exponent_bound K
  refine ⟨1 / 44, by norm_num, max n₀ n₁, fun n hn H hH => ?_⟩
  obtain ⟨N, G, hG, hR⟩ := hK n (le_of_max_le_left hn) H hH
  exact ⟨N, G, hG.trans (hn₁ n (le_of_max_le_right hn)), hR⟩

end CubicSize
