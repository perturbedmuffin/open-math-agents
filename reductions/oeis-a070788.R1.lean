import OMAStatements.S_oeis_a070788

-- Reduction oeis-a070788.R1 of A070788: Positive integers n such that the Reverse and Add! trajectory of n (presumably) does not join the trajectory of any m < n.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a070788_R1

open OMA.S_oeis_a070788

private theorem reverse_mod (d : ℕ) (base : 10 % d = 1) (n : ℕ) :
    rev n % d = n % d := by
  rw [rev, Nat.ofDigits_mod, base, Nat.ofDigits_one, List.sum_reverse]
  exact (Nat.modEq_digits_sum d 10 base n).symm

private theorem step_mod (d : ℕ) (base : 10 % d = 1) (n : ℕ) :
    T n % d = (n + n) % d := by
  rw [T, Nat.add_mod n (rev n) d, reverse_mod d base n, ← Nat.add_mod]

private theorem step_preserves (n : ℕ) :
    (T n % 3 = 0 ↔ n % 3 = 0) ∧ (T n % 9 = 0 ↔ n % 9 = 0) := by
  rw [step_mod 3 (by decide), step_mod 9 (by decide)]
  omega

private theorem iterate_preserves (n i : ℕ) :
    ((T^[i]) n % 3 = 0 ↔ n % 3 = 0) ∧ ((T^[i]) n % 9 = 0 ↔ n % 9 = 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨mod_three, mod_nine⟩ := step_preserves ((T^[i]) n)
    exact ⟨mod_three.trans ih.1, mod_nine.trans ih.2⟩

private theorem same_class_of_meet {x y i j : ℕ} (meet : (T^[i]) x = (T^[j]) y) :
    (x % 3 = 0 ↔ y % 3 = 0) ∧ (x % 9 = 0 ↔ y % 9 = 0) := by
  have left := iterate_preserves x i
  have right := iterate_preserves y j
  rw [meet] at left
  exact ⟨left.1.symm.trans right.1, left.2.symm.trans right.2⟩

/-- Pairs of starting terms that are coprime to 3. -/
def H1 : Prop :=
  ∀ x ∈ terms, ∀ y ∈ terms, x < y → x % 3 ≠ 0 → y % 3 ≠ 0 →
    ∀ i j : ℕ, (T^[i]) x ≠ (T^[j]) y

/-- Pairs of starting terms divisible by 3 with nonzero residue modulo 9. -/
def H2 : Prop :=
  ∀ x ∈ terms, ∀ y ∈ terms, x < y → x % 3 = 0 → y % 3 = 0 →
    x % 9 ≠ 0 → y % 9 ≠ 0 → ∀ i j : ℕ, (T^[i]) x ≠ (T^[j]) y

/-- Pairs of starting terms divisible by 9. -/
def H3 : Prop :=
  ∀ x ∈ terms, ∀ y ∈ terms, x < y → x % 9 = 0 → y % 9 = 0 →
    ∀ i j : ℕ, (T^[i]) x ≠ (T^[j]) y

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a070788.main := by
  intro h1 h2 h3
  have ordered : ∀ x ∈ terms, ∀ y ∈ terms, x < y → ∀ i j : ℕ, (T^[i]) x ≠ (T^[j]) y := by
    intro x hx y hy hxy i j meet
    obtain ⟨mod_three, mod_nine⟩ := same_class_of_meet meet
    by_cases hx9 : x % 9 = 0
    · exact h3 x hx y hy hxy hx9 (mod_nine.mp hx9) i j meet
    by_cases hx3 : x % 3 = 0
    · exact h2 x hx y hy hxy hx3 (mod_three.mp hx3) hx9 (mt mod_nine.mpr hx9) i j meet
    · exact h1 x hx y hy hxy hx3 (mt mod_three.mpr hx3) i j meet
  intro x hx y hy hxy i j
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ordered x hx y hy hlt i j
  · exact Ne.symm (ordered y hy x hx hgt j i)

end OMA.R_oeis_a070788_R1
