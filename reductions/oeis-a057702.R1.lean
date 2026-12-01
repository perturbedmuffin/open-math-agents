import OMAStatements.S_oeis_a057702

-- Reduction oeis-a057702.R1 of A057702: Even numbers not the sum of a pair of twin lucky numbers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the finite part: for every n ≤ 7040, n is a positive even number that is not a sum of two
--   twin lucky numbers exactly when n is one of the 63 listed terms (largest term 7038). It is a
--   finite verification (one run of Ulam's sieve up to 7042 and a sumset table).
-- H2 is the open tail: every even n > 7040 is a sum of two twin lucky numbers (numerically true
--   up to 2 * 10^6, where every even n in the upper half has at least 150 representations).
-- `main` glues them: below the cutoff by H1, above it no listed term occurs and H2 applies.

namespace OMA.R_oeis_a057702_R1

/-- Finite part: the membership test agrees with the 63-term list for every `n ≤ 7040`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 7040 →
    (OMA.S_oeis_a057702.IsA057702 n ↔ n ∈ OMA.S_oeis_a057702.a057702Terms)

/-- Tail: every even `n > 7040` is a sum of two twin lucky numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 7040 < n → Even n → OMA.S_oeis_a057702.IsSumOfTwoTwinLucky n

theorem terms_le (n : ℕ) (h : n ∈ OMA.S_oeis_a057702.a057702Terms) : n ≤ 7038 := by
  simp only [OMA.S_oeis_a057702.a057702Terms, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057702.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq]
  by_cases hn : n ≤ 7040
  · exact h1 n hn
  · have hn' : 7040 < n := Nat.lt_of_not_le hn
    constructor
    · rintro ⟨_, he, hns⟩
      exact absurd (h2 n hn' he) hns
    · intro hmem
      have := terms_le n hmem
      omega

end OMA.R_oeis_a057702_R1
