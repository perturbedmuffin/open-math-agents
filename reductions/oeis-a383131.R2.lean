import OMAStatements.S_oeis_a383131

-- A383131 reduces to boundedness of the orbits and uniqueness of the nonzero cycle.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a383131_R2

open OMA.S_oeis_a383131

/-- Every nonzero starting value has a bounded orbit. -/
def H1 : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∃ B : ℤ, ∀ k : ℕ, f^[k] n ∈ Set.Icc (-B) B

/-- The cycle `1 → 4 → -2 → 1` contains all nonzero periodic points. -/
def H2 : Prop :=
  ∀ (n : ℤ) (p : ℕ), n ≠ 0 → 0 < p → f^[p] n = n → n = 1 ∨ n = 4 ∨ n = -2

private lemma iterate_ne_zero {n : ℤ} (hn : n ≠ 0) (k : ℕ) : f^[k] n ≠ 0 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', f]
    split
    · rename_i he
      rw [Int.even_iff] at he
      omega
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383131.main := by
  intro bounded uniqueCycle n hn
  obtain ⟨B, hB⟩ := bounded n hn
  let orbit : ℕ → Set.Icc (-B) B := fun k => ⟨f^[k] n, hB k⟩
  have reachesOne {i j : ℕ} (hij : i < j) (heq : f^[i] n = f^[j] n) :
      ∃ k : ℕ, f^[k] n = 1 := by
    have periodic : f^[j - i] (f^[i] n) = f^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, f^[m] (f^[i] n) = 1 := by
      rcases uniqueCycle _ _ (iterate_ne_zero hn i) (by omega) periodic with h | h | h
      · exact ⟨0, h⟩
      · refine ⟨2, ?_⟩
        rw [h]
        decide
      · refine ⟨1, ?_⟩
        rw [h]
        decide
    exact ⟨m + i, by rw [Function.iterate_add_apply, hm]⟩
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have heq : f^[i] n = f^[j] n := congrArg Subtype.val hEq
  rcases lt_or_gt_of_ne hij with h | h
  · exact reachesOne h heq
  · exact reachesOne h heq.symm

end OMA.R_oeis_a383131_R2
