import FormalConjectures.Wikipedia.Dickson

-- Reduction Dickson.generalized_twin_primes.R2 of The generalized twin-prime conjecture
-- Credit: @perturbedmuffin

/-! Split the Möbius inversion formula for the von Mangoldt function at the fourth root of X.
The squarefree restriction makes its support consist of primes. The two estimates are dyadic
versions of the short-divisor main term and a signed long-divisor lower bound, inspired by
sections 3 and 4 of Murty and Vatwani, *Twin primes and the parity problem*.
-/

open Filter Finset Real
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace OMA.R_Dickson_generalized_twin_primes_R2

/-- A positive linear lower bound on the short-divisor contribution. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * (X : ℝ) ≤
      ∑ p ∈ (Ioc X (2 * X)).filter (fun p => p.Prime ∧ Squarefree (p + 2 * k)),
        log (p : ℝ) *
          ∑ d ∈ (p + 2 * k).divisors.filter (fun d => d ≤ X.sqrt.sqrt),
            -(μ d : ℝ) * log (d : ℝ)

/-- The signed long-divisor contribution admits arbitrarily small linear losses. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℕ in atTop,
    -ε * (X : ℝ) ≤
      ∑ p ∈ (Ioc X (2 * X)).filter (fun p => p.Prime ∧ Squarefree (p + 2 * k)),
        log (p : ℝ) *
          ∑ d ∈ (p + 2 * k).divisors.filter (fun d => X.sqrt.sqrt < d),
            -(μ d : ℝ) * log (d : ℝ)

lemma short_add_long (n y : ℕ) :
    (∑ d ∈ n.divisors.filter (fun d => d ≤ y), -(μ d : ℝ) * log (d : ℝ)) +
      (∑ d ∈ n.divisors.filter (fun d => y < d), -(μ d : ℝ) * log (d : ℝ)) =
        Λ n := by
  calc
    _ = ∑ d ∈ n.divisors, -(μ d : ℝ) * log (d : ℝ) := by
      simpa only [not_le] using
        (sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ y)
          (fun d => -(μ d : ℝ) * log (d : ℝ)))
    _ = Λ n := by
      simp only [neg_mul, sum_neg_distrib, ← ArithmeticFunction.log_apply,
        ArithmeticFunction.sum_moebius_mul_log_eq, neg_neg]

theorem main : H1 → H2 → type_of% @Dickson.generalized_twin_primes := by
  intro hshort hlong k hk
  obtain ⟨c, hc, hshort⟩ := hshort k hk
  have hlong := hlong k hk (c / 2) (by positivity)
  rw [Set.infinite_coe_iff, Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨X, ⟨hB, hA⟩, hX⟩ := ((hlong.and_eventually hshort).and_eventually
    (eventually_ge_atTop (max M 1))).exists
  let s := (Ioc X (2 * X)).filter (fun p => p.Prime ∧ Squarefree (p + 2 * k))
  let a (p : ℕ) := ∑ d ∈ (p + 2 * k).divisors.filter (fun d => d ≤ X.sqrt.sqrt),
    -(μ d : ℝ) * log (d : ℝ)
  let b (p : ℕ) := ∑ d ∈ (p + 2 * k).divisors.filter (fun d => X.sqrt.sqrt < d),
    -(μ d : ℝ) * log (d : ℝ)
  change c * (X : ℝ) ≤ ∑ p ∈ s, log (p : ℝ) * a p at hA
  change -(c / 2) * (X : ℝ) ≤ ∑ p ∈ s, log (p : ℝ) * b p at hB
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsum : 0 < ∑ p ∈ s, log (p : ℝ) * Λ (p + 2 * k) := by
    calc
      0 < (c / 2) * (X : ℝ) := mul_pos (by positivity) hXpos
      _ = c * (X : ℝ) + -(c / 2) * (X : ℝ) := by ring
      _ ≤ (∑ p ∈ s, log (p : ℝ) * a p) + ∑ p ∈ s, log (p : ℝ) * b p :=
        add_le_add hA hB
      _ = ∑ p ∈ s, log (p : ℝ) * Λ (p + 2 * k) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        rw [← mul_add]
        congr 1
        exact short_add_long _ _
  obtain ⟨p, hp, hpos⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (by simpa only [sum_const_zero] using hsum)
  obtain ⟨hpRange, hpPrime, hpSquarefree⟩ := mem_filter.mp hp
  have hMangoldt : Λ (p + 2 * k) ≠ 0 := by
    intro hzero
    simp [hzero] at hpos
  have hpShiftedPrime := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hpSquarefree, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hMangoldt⟩
  exact ⟨p, ⟨hpPrime, hpShiftedPrime⟩,
    (le_max_left M 1 |>.trans hX).trans_lt (mem_Ioc.mp hpRange).1⟩

end OMA.R_Dickson_generalized_twin_primes_R2
