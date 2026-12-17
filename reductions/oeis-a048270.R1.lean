import OMAStatements.S_oeis_a048270

-- Reduction oeis-a048270.R1 of A048270: Sequence of 2 Pythagorean triangles, each with a leg and hypotenuse prime. The leg of the second triangle is the hypotenuse of the
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A chained pair is a tuple (p, b, q, c, r) with p, q, r prime, b, c > 0, p^2 + b^2 = q^2 and
-- q^2 + c^2 = r^2.  Since (q - b)(q + b) = p^2 with p prime and q > b, the only factorisation is
-- q - b = 1, q + b = p^2, so q = (p^2+1)/2 and b = (p^2-1)/2, and likewise r = (q^2+1)/2 and
-- c = (q^2-1)/2.  Every tuple is therefore determined by its first prime p, and the target is
-- the infinitude of the prime chain p -> (p^2+1)/2 -> (((p^2+1)/2)^2+1)/2.
--
-- H1 is exactly that chain infinitude: a Schinzel Hypothesis H instance (stronger than Landau's
-- n^2+1 problem), which is the open core.  H2 is the Pythagorean identity for the determined
-- triple, which holds for every odd m and needs no primality.
--
-- `main` does the index change in the other direction, which is where the work is: it discards
-- p = 2 (where the truncating division makes (p^2+1)/2 = 2 pass H1 while 2^2 + 1^2 ≠ 2^2),
-- writes an odd p as 2t+1 to get (p^2+1)/2 = 2t^2+2t+1 and (p^2-1)/2 = 2t^2+2t, checks that the
-- second hypotenuse is again odd (so H2 applies a second time) and that both legs are positive
-- (which needs t ≥ 1, i.e. p ≠ 1), and transports infinitude along p ↦ (p, b, q, c, r), injective
-- because p is the first coordinate.

namespace OMA.R_oeis_a048270_R1

def H1 : Prop :=
  {p : ℕ | p.Prime ∧ ((p ^ 2 + 1) / 2).Prime ∧ (((((p ^ 2 + 1) / 2)) ^ 2 + 1) / 2).Prime}.Infinite

def H2 : Prop := ∀ m : ℕ, m % 2 = 1 → m ^ 2 + ((m ^ 2 - 1) / 2) ^ 2 = ((m ^ 2 + 1) / 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048270.main := by
  classical
  intro h1 h2
  set S : Set ℕ :=
    {p : ℕ | p.Prime ∧ ((p ^ 2 + 1) / 2).Prime ∧ (((((p ^ 2 + 1) / 2)) ^ 2 + 1) / 2).Prime} with hS
  have hinf : (S \ {2}).Infinite := h1.sdiff (Set.toFinite _)
  set f : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun p =>
    (p, (p ^ 2 - 1) / 2, (p ^ 2 + 1) / 2,
      ((((p ^ 2 + 1) / 2)) ^ 2 - 1) / 2, (((((p ^ 2 + 1) / 2)) ^ 2 + 1) / 2)) with hf
  have hinj : Set.InjOn f (S \ {2}) := by
    intro x _ y _ hxy
    exact congrArg Prod.fst hxy
  have hsub : f '' (S \ {2}) ⊆ {t : ℕ × ℕ × ℕ × ℕ × ℕ |
      let (p, b, q, c, r) := t
      Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 0 < b ∧ 0 < c ∧
      p ^ 2 + b ^ 2 = q ^ 2 ∧ q ^ 2 + c ^ 2 = r ^ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨hpp, hqp, hrp⟩, hp2⟩ := hp
    have hne2 : p ≠ 2 := by simpa using hp2
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hne2)
    obtain ⟨t, rfl⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; norm_num at hpp
      · exact h
    have hsq : (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by ring
    have hq : ((2 * t + 1) ^ 2 + 1) / 2 = 2 * t ^ 2 + 2 * t + 1 := by rw [hsq]; omega
    have hb : ((2 * t + 1) ^ 2 - 1) / 2 = 2 * t ^ 2 + 2 * t := by rw [hsq]; omega
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht
    have hqodd : (((2 * t + 1) ^ 2 + 1) / 2) % 2 = 1 := by rw [hq]; omega
    have hq3 : 3 ≤ ((2 * t + 1) ^ 2 + 1) / 2 := by rw [hq]; omega
    refine ⟨hpp, hqp, hrp, ?_, ?_, h2 _ hodd, h2 _ hqodd⟩
    · rw [hb]; omega
    · set q := ((2 * t + 1) ^ 2 + 1) / 2 with hqdef
      have hq9 : 9 ≤ q ^ 2 := by nlinarith
      omega
  exact Set.Infinite.mono hsub (hinf.image hinj)

end OMA.R_oeis_a048270_R1
