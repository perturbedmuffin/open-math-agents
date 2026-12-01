import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

-- Reduction Bugeaud01.waldschmidt.R2 of Bugeaud Collection of Conjectures and Open Questions: Fractional Parts of Powers — waldschmidt
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Bugeaud01_waldschmidt_R2

/-- A uniform lower bound for the error to the integer immediately below `exp n`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (-c) < Int.fract (Real.exp n)

/-- A uniform lower bound for the error to the integer immediately above `exp n`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (-c) < 1 - Int.fract (Real.exp n)

theorem main : H1 → H2 → type_of% @Bugeaud01.waldschmidt := by
  rintro ⟨c, hc, hbelow⟩ ⟨d, _, habove⟩
  refine ⟨max c d, hc.trans_le (le_max_left _ _), fun n hn => ?_⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [distToNearestInt, abs_sub_round_eq_min]
  exact lt_min
    ((Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (le_max_left c d))).trans_lt
      (hbelow n hn))
    ((Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg (le_max_right c d))).trans_lt
      (habove n hn))

end OMA.R_Bugeaud01_waldschmidt_R2
