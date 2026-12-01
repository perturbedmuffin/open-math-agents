import OMAStatements.S_oeis_a401368

namespace OMA.R_oeis_a401368_R2

open OMA.S_oeis_a401368

/-- In the even anchor indices, use the lower member of an ordinary twin
pair and the lower member of an ordinary cousin pair. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m → ∃ a b : ℕ,
    a + b = m ∧ (6 * a - 1).Prime ∧ (6 * a + 1).Prime ∧
      (6 * b + 1).Prime ∧ (6 * b + 5).Prime

/-- The same anchor-sum assertion for odd indices. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Odd m → ∃ a b : ℕ,
    a + b = m ∧ (6 * a - 1).Prime ∧ (6 * a + 1).Prime ∧
      (6 * b + 1).Prime ∧ (6 * b + 5).Prime

/-- Choosing the endpoints of the two given pairs independently covers
four consecutive even totals. -/
lemma sums_of_pair_endpoints {a b n : ℕ} (ha₀ : (6 * a - 1).Prime)
    (ha₁ : (6 * a + 1).Prime) (hb₀ : (6 * b + 1).Prime) (hb₁ : (6 * b + 5).Prime)
    (hlo : 3 * (a + b) ≤ n) (hhi : n ≤ 3 * (a + b) + 3) :
    ∃ p q : ℕ, IsTwinPrime p ∧ IsCousinPrime q ∧ p + q = 2 * n := by
  have ha : 0 < a := by
    have := ha₀.two_le
    omega
  have twinLow : IsTwinPrime (6 * a - 1) := by
    refine ⟨ha₀, Or.inr ?_⟩
    rwa [show 6 * a - 1 + 2 = 6 * a + 1 by omega]
  have twinHigh : IsTwinPrime (6 * a + 1) := by
    refine ⟨ha₁, Or.inl ?_⟩
    rwa [show 6 * a + 1 - 2 = 6 * a - 1 by omega]
  have cousinLow : IsCousinPrime (6 * b + 1) := by
    refine ⟨hb₀, Or.inr ?_⟩
    rwa [show 6 * b + 1 + 4 = 6 * b + 5 by omega]
  have cousinHigh : IsCousinPrime (6 * b + 5) := by
    refine ⟨hb₁, Or.inl ?_⟩
    rwa [show 6 * b + 5 - 4 = 6 * b + 1 by omega]
  have hcases : n = 3 * (a + b) ∨ n = 3 * (a + b) + 1 ∨
      n = 3 * (a + b) + 2 ∨ n = 3 * (a + b) + 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨_, _, twinLow, cousinLow, by omega⟩
  · exact ⟨_, _, twinHigh, cousinLow, by omega⟩
  · exact ⟨_, _, twinLow, cousinHigh, by omega⟩
  · exact ⟨_, _, twinHigh, cousinHigh, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401368.main := by
  intro evenAnchors oddAnchors n hn
  by_cases hlarge : 6 ≤ n
  · have hm : 2 ≤ n / 3 := by omega
    have hAnchor : ∃ a b : ℕ, a + b = n / 3 ∧
        (6 * a - 1).Prime ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime ∧ (6 * b + 5).Prime := by
      rcases Nat.even_or_odd (n / 3) with he | ho
      · exact evenAnchors (n / 3) hm he
      · exact oddAnchors (n / 3) hm ho
    obtain ⟨a, b, hsum, ha₀, ha₁, hb₀, hb₁⟩ := hAnchor
    exact sums_of_pair_endpoints ha₀ ha₁ hb₀ hb₁ (by omega) (by omega)
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    have twin3 : IsTwinPrime 3 := ⟨Nat.prime_three, Or.inr Nat.prime_five⟩
    have twin5 : IsTwinPrime 5 := ⟨Nat.prime_five, Or.inl Nat.prime_three⟩
    have cousin3 : IsCousinPrime 3 := ⟨Nat.prime_three, Or.inr Nat.prime_seven⟩
    have cousin7 : IsCousinPrime 7 := ⟨Nat.prime_seven, Or.inl Nat.prime_three⟩
    rcases hcases with rfl | rfl | rfl
    · exact ⟨3, 3, twin3, cousin3, rfl⟩
    · exact ⟨5, 3, twin5, cousin3, rfl⟩
    · exact ⟨3, 7, twin3, cousin7, rfl⟩

end OMA.R_oeis_a401368_R2
