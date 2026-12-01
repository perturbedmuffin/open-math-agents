import OMAStatements.S_oeis_a360521

-- Reduction oeis-a360521.R1 of A360521 (the Fuzzball sequence is a permutation of the positive integers).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 (well-definedness): after any finite list of terms an admissible next term exists, i.e. the
--   set whose infimum defines `next l` is nonempty (a string longer than the concatenation cannot
--   occur in it, so every large k is admissible).
-- H2 (the open core): every positive integer occurs in the sequence.
-- `main` does the structural work: from H1 the infimum is attained, so every a(n), n ≥ 1, is
--   positive and differs from all earlier terms (injectivity); with H2 this is the bijection.

namespace OMA.R_oeis_a360521_R1

/-- Well-definedness: the candidate set of `next l` is never empty. -/
def H1 : Prop :=
  ∀ l : List ℕ, ∃ k : ℕ, 0 < k ∧ k ∉ l ∧
    ¬ OMA.S_oeis_a360521.binStr (l.getLastD 0 + k) <:+: OMA.S_oeis_a360521.concatBin l ∧
    ¬ (OMA.S_oeis_a360521.binStr (l.getLastD 0 + k)).reverse <:+:
        OMA.S_oeis_a360521.concatBin l

/-- Surjectivity: every positive integer is a term. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a360521.a n = m

theorem next_spec (h1 : H1) (l : List ℕ) :
    0 < OMA.S_oeis_a360521.next l ∧ OMA.S_oeis_a360521.next l ∉ l := by
  have hne : {k : ℕ | 0 < k ∧ k ∉ l ∧
      ¬ OMA.S_oeis_a360521.binStr (l.getLastD 0 + k) <:+: OMA.S_oeis_a360521.concatBin l ∧
      ¬ (OMA.S_oeis_a360521.binStr (l.getLastD 0 + k)).reverse <:+:
        OMA.S_oeis_a360521.concatBin l}.Nonempty := h1 l
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2.1⟩

theorem a_succ (n : ℕ) :
    OMA.S_oeis_a360521.a (n + 1) = OMA.S_oeis_a360521.next (OMA.S_oeis_a360521.terms n) := by
  simp [OMA.S_oeis_a360521.a, OMA.S_oeis_a360521.terms]

theorem a_mem_terms : ∀ n i : ℕ, i ≤ n →
    OMA.S_oeis_a360521.a i ∈ OMA.S_oeis_a360521.terms n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [OMA.S_oeis_a360521.a, OMA.S_oeis_a360521.terms]
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · have := ih i (by omega)
      simp only [OMA.S_oeis_a360521.terms, List.mem_append]
      exact Or.inl this
    · have : i = n + 1 := by omega
      subst this
      rw [a_succ]
      simp [OMA.S_oeis_a360521.terms]

theorem a_pos (h1 : H1) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a360521.a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ]
  exact (next_spec h1 _).1

theorem a_ne_of_lt (h1 : H1) {i j : ℕ} (hij : i < j) :
    OMA.S_oeis_a360521.a i ≠ OMA.S_oeis_a360521.a j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  intro h
  have h2 := (next_spec h1 (OMA.S_oeis_a360521.terms m)).2
  rw [← a_succ, ← h] at h2
  exact h2 (a_mem_terms m i (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360521.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos h1 n hn, ?_, ?_⟩
  · intro i _ j _ hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact a_ne_of_lt h1 h hij
    · exact a_ne_of_lt h1 h hij.symm
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := h2 m hm
    exact ⟨n, hn, rfl⟩

end OMA.R_oeis_a360521_R1
