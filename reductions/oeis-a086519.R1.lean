import OMAStatements.S_oeis_a086519

-- Reduction oeis-a086519.R1 of A086519: a(n) is the least prime not already used such that (a(n)+a(n-1))/2 is prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- `a` is the greedy sequence: a 0 = 3 and a (n+1) is the least prime p, not among a 0 .. a n,
-- with (a n + p)/2 prime.  The target says every prime p = 7 (mod 12) occurs.
--
-- The two facts about the greedy rule that the proof needs are isolated as H1 and H2:
--   H1 : the greedy choice is never stuck -- at every index some unused prime p has (a n + p)/2
--        prime.  This is what makes `a (n+1)` an actual member of the eligible set (otherwise
--        `sInf` of an empty set is the junk value 0) and hence makes the terms pairwise distinct.
--   H2 : for a prime p = 7 (mod 12) there are arbitrarily late indices n with (a n + p)/2 prime,
--        i.e. p stays a candidate forever.
--
-- `main` runs the appearance argument on top of them: H1 gives `a (n+1) ∈ E n`, so the terms are
-- pairwise distinct and `a` is injective, so only finitely many indices carry a value ≤ p.  If p
-- never occurred it would still be unused at every index, so at any index n supplied by H2 it
-- would be eligible, and minimality of `sInf` would force `a (n+1) ≤ p` at an arbitrarily late
-- index -- contradicting finiteness.  Neither H mentions minimality, and neither implies the
-- other: H1 is about the sequence continuing, H2 about one prescribed prime staying available.

namespace OMA.R_oeis_a086519_R1

open OMA.S_oeis_a086519

/-- The set of primes eligible at index `n`: unused so far and averaging to a prime with `a n`. -/
private def Elig (n : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (∀ i : Fin (n + 1), a i.val ≠ p) ∧ ∃ q : ℕ, q.Prime ∧ a n + p = 2 * q}

private lemma a_succ (n : ℕ) : a (n + 1) = sInf (Elig n) := by
  rw [a]
  rfl

def H1 : Prop := ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧
    (∀ i : Fin (n + 1), OMA.S_oeis_a086519.a i.val ≠ p) ∧
    ∃ q : ℕ, q.Prime ∧ OMA.S_oeis_a086519.a n + p = 2 * q

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 12 = 7 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ q : ℕ, q.Prime ∧ OMA.S_oeis_a086519.a n + p = 2 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086519.main := by
  intro h1 h2 p hp hp12
  by_contra hno
  simp only [not_exists] at hno
  have hmem : ∀ n : ℕ, a (n + 1) ∈ Elig n := by
    intro n
    rw [a_succ]
    exact Nat.sInf_mem (h1 n)
  have hne : ∀ i j : ℕ, i < j → a i ≠ a j := by
    intro i j hij
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact (hmem m).2.1 ⟨i, by omega⟩
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hne i j h)
    · exact h
    · exact absurd hij.symm (hne j i h)
  have hfin : (a ⁻¹' (Set.Iic p)).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iic p)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨n, hnN, q, hq, hqeq⟩ := h2 p hp hp12 (N + 1)
  have hpE : p ∈ Elig n := ⟨hp, fun i hc => hno i.val hc, ⟨q, hq, hqeq⟩⟩
  have hle : a (n + 1) ≤ p := by
    rw [a_succ]
    exact Nat.sInf_le hpE
  have hbd : n + 1 ≤ N := hN hle
  omega

end OMA.R_oeis_a086519_R1
