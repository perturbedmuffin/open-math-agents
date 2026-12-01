import OMAStatements.S_oeis_a260418

-- Reduction oeis-a260418.R1 of A260418: Number of ways to write 12*n+5 as 4*x^4 + 4*y^2 + z^2, where x is a nonnegative integer, and y and z are positive integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sun's three statements split at `n = 40000`, just above the last listed exception `39688`.

* H1, finite: statement (i) for every `n ≤ 40000`. It is a finite computation: two distinct
  representations for every unlisted `n` and an exhaustive count (`x ≤ 18`, `y ≤ 346`) for the
  ten listed `n`.
* H2, finite: statements (ii) and (iii) for every `n ≤ 40000`, one witness each.
* H3, open: beyond `40000` the number `12n + 5` has at least two representations.
* H4, open: statements (ii) and (iii) beyond `40000`.

The finite part is split in two because each half alone needs about 40000 packed witnesses, close
to the size limit of one proof file. `main` splits every statement at `40000`. Beyond it, H3 gives
`a n > 0`, and it also gives `a n ≠ 1`, which matches the list because every listed value is at
most `39688`.
-/

namespace OMA.R_oeis_a260418_R1

open OMA.S_oeis_a260418

/-- Finite part of (i): `a n > 0`, and `a n = 1` exactly for the ten listed `n ≤ 40000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 40000 →
    0 < a n ∧ (a n = 1 ↔ n ∈ ({0, 4, 54, 159, 289, 999, 1175, 1404, 16391, 39688} : Finset ℕ))

/-- Finite part of (ii) and (iii): one representation of each kind for every `n ≤ 40000`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 40000 →
    (∃ x y z : ℤ, 0 < x ∧ 0 < z ∧ (24 * n + 4 : ℤ) = 3 * x ^ 4 + 24 * y ^ 2 + z ^ 2) ∧
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 24 * n + 13 = 3 * x ^ 4 + 9 * y ^ 2 + z ^ 2

/-- Open part of (i): beyond `40000`, `12n + 5` has at least two representations. -/
def H3 : Prop :=
  ∀ n : ℕ, 40000 < n → 2 ≤ a n

/-- Open part of (ii) and (iii) beyond `40000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 40000 < n →
    (∃ x y z : ℤ, 0 < x ∧ 0 < z ∧ (24 * n + 4 : ℤ) = 3 * x ^ 4 + 24 * y ^ 2 + z ^ 2) ∧
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 24 * n + 13 = 3 * x ^ 4 + 9 * y ^ 2 + z ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a260418.main := by
  intro h1 h2 h3 h4
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rcases le_or_gt n 40000 with hn | hn
    · exact (h1 n hn).1
    · have h := h3 n hn
      omega
  · rcases le_or_gt n 40000 with hn | hn
    · exact (h1 n hn).2
    · have h := h3 n hn
      constructor
      · intro h'
        omega
      · intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
  · rcases le_or_gt n 40000 with hn | hn
    · exact (h2 n hn).1
    · exact (h4 n hn).1
  · rcases le_or_gt n 40000 with hn | hn
    · exact (h2 n hn).2
    · exact (h4 n hn).2

end OMA.R_oeis_a260418_R1
