import OMAStatements.S_mo_316298

namespace OMA.R_mo_316298_R2

/-- Odd parameters can be lifted from m to 2m. The ten exceptional odd
inputs below are handled by explicit representations at m, 2m, and 8m. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ∉ [13, 39, 77, 89, 97, 113, 153, 327, 759, 1551] →
    ∃ x y z : ℕ, 0 < z ∧ Odd z ∧ m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

/-- The other dyadic seed is 4m with even z, for positive odd m. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    ∃ x y z : ℕ, 0 < z ∧ Even z ∧ 4 * m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

lemma totient_double_square_of_even {z : ℕ} (hz : Even z) :
    Nat.totient ((2 * z) ^ 2) = 4 * Nat.totient (z ^ 2) := by
  have hsq : Even (z ^ 2) := by
    obtain ⟨a, ha⟩ := hz
    refine ⟨2 * a ^ 2, ?_⟩
    rw [ha]
    ring
  have hdouble : Even (2 * (z ^ 2)) := ⟨z ^ 2, by ring⟩
  rw [show (2 * z) ^ 2 = 2 * (2 * z ^ 2) by ring,
    Nat.totient_two_mul_of_even hdouble, Nat.totient_two_mul_of_even hsq]
  ring

lemma totient_double_square_of_odd {z : ℕ} (hz : Odd z) :
    Nat.totient ((2 * z) ^ 2) = 2 * Nat.totient (z ^ 2) := by
  have hsq : Odd (z ^ 2) := by
    obtain ⟨a, ha⟩ := hz
    refine ⟨2 * a * (a + 1), ?_⟩
    rw [ha]
    ring
  have hdouble : Even (2 * (z ^ 2)) := ⟨z ^ 2, by ring⟩
  rw [show (2 * z) ^ 2 = 2 * (2 * z ^ 2) by ring,
    Nat.totient_two_mul_of_even hdouble, Nat.totient_two_mul_of_odd hsq]

lemma double_with_even_witness {m : ℕ}
    (h : ∃ x y z : ℕ, 0 < z ∧ Odd z ∧ m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) :
    ∃ x y z : ℕ, 0 < z ∧ Even z ∧ 2 * m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  obtain ⟨x, y, z, hz, hodd, hm⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (x + y) ^ 2 + d ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
    rcases le_total x y with hxy | hyx
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hxy
      exact ⟨e, by ring⟩
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hyx
      exact ⟨e, by ring⟩
  refine ⟨x + y, d, 2 * z, by omega, ⟨z, by ring⟩, ?_⟩
  rw [totient_double_square_of_odd hodd, hd, hm]
  ring

lemma scale_four {m : ℕ}
    (h : ∃ x y z : ℕ, 0 < z ∧ Even z ∧ m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2))
    (k : ℕ) :
    ∃ x y z : ℕ, 0 < z ∧ Even z ∧ 4 ^ k * m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨x, y, z, hz, heven, hrepr⟩ := ih
    refine ⟨2 * x, 2 * y, 2 * z, by omega, ⟨z, by ring⟩, ?_⟩
    calc
      4 ^ (k + 1) * m = 4 * (4 ^ k * m) := by rw [pow_succ]; ring
      _ = _ := by rw [hrepr, totient_double_square_of_even heven]; ring

lemma forget_even {n : ℕ}
    (h : ∃ x y z : ℕ, 0 < z ∧ Even z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) :
    ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  obtain ⟨x, y, z, hz, _, hrepr⟩ := h
  exact ⟨x, y, z, hz, hrepr⟩

set_option maxRecDepth 4096 in
lemma exceptional_seeds {m : ℕ} (hm : m ∈ [13, 39, 77, 89, 97, 113, 153, 327, 759, 1551]) :
    (∃ x y z : ℕ, 0 < z ∧ m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) ∧
    (∃ x y z : ℕ, 0 < z ∧ 2 * m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) ∧
    (∃ x y z : ℕ, 0 < z ∧ Even z ∧ 8 * m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, 2, 4, by decide, by decide⟩, ⟨0, 5, 1, by decide, by decide⟩,
      ⟨6, 6, 8, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 6, 2, by decide, by decide⟩, ⟨6, 6, 3, by decide, by decide⟩,
      ⟨4, 16, 10, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 8, 6, by decide, by decide⟩, ⟨3, 12, 1, by decide, by decide⟩,
      ⟨10, 22, 8, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨0, 9, 4, by decide, by decide⟩, ⟨1, 13, 4, by decide, by decide⟩,
      ⟨2, 26, 8, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨5, 8, 4, by decide, by decide⟩, ⟨7, 12, 1, by decide, by decide⟩,
      ⟨4, 26, 14, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 10, 6, by decide, by decide⟩, ⟨0, 15, 1, by decide, by decide⟩,
      ⟨14, 26, 8, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 12, 4, by decide, by decide⟩, ⟨4, 17, 1, by decide, by decide⟩,
      ⟨6, 34, 8, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨1, 18, 2, by decide, by decide⟩, ⟨13, 22, 1, by decide, by decide⟩,
      ⟨0, 48, 26, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨9, 26, 2, by decide, by decide⟩, ⟨19, 34, 1, by decide, by decide⟩,
      ⟨16, 76, 10, by decide, by decide, by decide⟩⟩
  · exact ⟨⟨18, 35, 2, by decide, by decide⟩, ⟨12, 54, 7, by decide, by decide⟩,
      ⟨68, 88, 10, by decide, by decide, by decide⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_316298.main := by
  intro oddSeeds evenSeeds n hn
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rcases Nat.even_or_odd k with ⟨j, hk⟩ | ⟨j, hk⟩
  · have heq : 2 ^ k * m = 4 ^ j * m := by
      rw [show k = 2 * j by omega, pow_mul]
      norm_num
    rw [heq]
    cases j with
    | zero =>
      simp only [pow_zero, one_mul]
      by_cases hExceptional : m ∈ [13, 39, 77, 89, 97, 113, 153, 327, 759, 1551]
      · exact (exceptional_seeds hExceptional).1
      · obtain ⟨x, y, z, hz, _, hrepr⟩ := oddSeeds m hm hExceptional
        exact ⟨x, y, z, hz, hrepr⟩
    | succ j =>
      rw [show 4 ^ (j + 1) * m = 4 ^ j * (4 * m) by rw [pow_succ]; ring]
      exact forget_even (scale_four (evenSeeds m hm) j)
  · have heq : 2 ^ k * m = 4 ^ j * (2 * m) := by
      rw [show k = 2 * j + 1 by omega, pow_succ, pow_mul]
      change (4 ^ j * 2) * m = 4 ^ j * (2 * m)
      ring
    rw [heq]
    by_cases hExceptional : m ∈ [13, 39, 77, 89, 97, 113, 153, 327, 759, 1551]
    · obtain ⟨_, hTwo, hEight⟩ := exceptional_seeds hExceptional
      cases j with
      | zero => simpa using hTwo
      | succ j =>
        rw [show 4 ^ (j + 1) * (2 * m) = 4 ^ j * (8 * m) by rw [pow_succ]; ring]
        exact forget_even (scale_four hEight j)
    · exact forget_even (scale_four (double_with_even_witness (oddSeeds m hm hExceptional)) j)

end OMA.R_mo_316298_R2
