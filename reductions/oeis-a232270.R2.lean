import OMAStatements.S_oeis_a232270

-- The square-witness conjecture is the positivity part of OEIS A233544.
-- With a twice-square witness it yields two decompositions. Otherwise a second square is needed.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a232270_R2

open OMA.S_oeis_a232270
open ArithmeticFunction

/-- Every large `n` has a witness whose first summand is a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 105 < n → ∃ x ∈ Finset.Icc 1 (n / 2),
    IsSquare x ∧ (sigma 1 x + Nat.totient (n - x)).Prime

/-- When twice-squares supply no witness, two distinct squares suffice. -/
def H2 : Prop :=
  ∀ n : ℕ, 105 < n →
    (∀ k : ℕ, 0 < k → 2 * k ^ 2 ≤ n / 2 →
      ¬ (sigma 1 (2 * k ^ 2) + Nat.totient (n - 2 * k ^ 2)).Prime) →
    ∃ x y : ℕ, x ≠ y ∧
      (x ∈ Finset.Icc 1 (n / 2) ∧ IsSquare x ∧ (sigma 1 x + Nat.totient (n - x)).Prime) ∧
      (y ∈ Finset.Icc 1 (n / 2) ∧ IsSquare y ∧ (sigma 1 y + Nat.totient (n - y)).Prime)

private lemma twice_square_is_nonsquare {k : ℕ} (hk : 0 < k) : ¬ IsSquare (2 * k ^ 2) := by
  rintro ⟨m, hm⟩
  have heq := congrArg (fun x : ℕ => x.factorization 2) (show 2 * k ^ 2 = m ^ 2 by
    simpa [pow_two] using hm)
  simp only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (pow_ne_zero _ (ne_of_gt hk)),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Nat.prime_two.factorization_self,
    smul_eq_mul] at heq
  omega

private lemma two_witnesses {n x y : ℕ} (hxy : x ≠ y)
    (hx : x ∈ Finset.Icc 1 (n / 2)) (hxp : (sigma 1 x + Nat.totient (n - x)).Prime)
    (hy : y ∈ Finset.Icc 1 (n / 2)) (hyp : (sigma 1 y + Nat.totient (n - y)).Prime) :
    2 ≤ a n := by
  unfold a
  exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxp⟩,
    y, Finset.mem_filter.mpr ⟨hy, hyp⟩, hxy⟩

/-- Exact verification on the finite interval containing the six exceptional values. -/
def H3 : Prop :=
  ∀ n : ℕ, n ≤ 105 → (1 < n → 0 < a n) ∧
    (a n = 1 ↔ n ∈ ({2, 3, 4, 29, 70, 105} : Finset ℕ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232270.main := by
  intro square anotherSquare smallCases
  have tail (n : ℕ) (hn : 105 < n) : 2 ≤ a n := by
    by_cases htwice : ∃ k : ℕ, 0 < k ∧ 2 * k ^ 2 ≤ n / 2 ∧
        (sigma 1 (2 * k ^ 2) + Nat.totient (n - 2 * k ^ 2)).Prime
    · obtain ⟨k, hk, hkn, hkp⟩ := htwice
      obtain ⟨x, hx, hxsq, hxp⟩ := square n hn
      have hne : x ≠ 2 * k ^ 2 := fun heq => twice_square_is_nonsquare hk (heq ▸ hxsq)
      have hpos : 1 ≤ 2 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
      exact two_witnesses hne hx hxp (Finset.mem_Icc.mpr ⟨hpos, hkn⟩) hkp
    · obtain ⟨x, y, hxy, ⟨hx, _, hxp⟩, ⟨hy, _, hyp⟩⟩ := anotherSquare n hn
        (fun k hk hkn hkp => htwice ⟨k, hk, hkn, hkp⟩)
      exact two_witnesses hxy hx hxp hy hyp
  constructor
  · intro n hn
    by_cases hsmall : n ≤ 105
    · exact (smallCases n hsmall).1 hn
    · exact lt_of_lt_of_le (by decide) (tail n (by omega))
  · ext n
    change a n = 1 ↔ n ∈ ({2, 3, 4, 29, 70, 105} : Set ℕ)
    by_cases hsmall : n ≤ 105
    · simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using (smallCases n hsmall).2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h := tail n (by omega)
      omega

end OMA.R_oeis_a232270_R2
