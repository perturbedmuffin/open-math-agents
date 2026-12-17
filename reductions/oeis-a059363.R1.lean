import OMAStatements.S_oeis_a059363

-- Reduction oeis-a059363.R1 of A059363: Lexicographically earliest increasing sequence of positive integers such that A001222(a(i)+a(j)) = A001222(a(i)) + A001222(a(j)).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- `a n = Nat.nth accepted (n-1)`, so the target "Ω (a n) = 2 for n > 2" has three parts: the
-- accepted set must be infinite (otherwise `Nat.nth` returns the junk value 0 and Ω = 0), the
-- n-th accepted number must exceed 2, and its number of prime factors must be exactly 2.
--
-- `main` supplies everything that follows from the greedy rule itself:
--   * `acceptedThrough` only grows and only ever holds numbers ≤ its argument, so a number
--     accepted at step k passed the test against every earlier accepted number;
--   * 1 is accepted, so every accepted k satisfies Ω (1 + k) = Ω k.  If Ω k were 1 then both k
--     and k+1 would be prime, impossible for k > 2; if Ω k were 0 then k ≤ 1.  Hence 2 ≤ Ω k:
--     the lower bound of the target is proved here, not assumed;
--   * 0 is not accepted, so strict monotonicity of `Nat.nth` pushes the term of index ≥ 2 past 2.
-- What is left are the two genuinely open halves:
--   H1 : the accepted set is infinite (the sequence does not run dry);
--   H2 : no accepted number above 2 has three or more prime factors (the upper bound).

namespace OMA.R_oeis_a059363_R1

open OMA.S_oeis_a059363

open scoped ArithmeticFunction.Omega

private lemma le_of_mem : ∀ b x : ℕ, x ∈ acceptedThrough b → x ≤ b := by
  intro b
  induction b with
  | zero => intro x hx; simp [acceptedThrough] at hx
  | succ b ih =>
    intro x hx
    rw [acceptedThrough] at hx
    by_cases hc : (acceptedThrough b).all (fun y => Ω (y + (b + 1)) == Ω y + Ω (b + 1))
    · simp only [hc, if_true] at hx
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact le_trans (ih x h) (by omega)
    · simp only [hc] at hx
      exact le_trans (ih x hx) (by omega)

private lemma subset_succ (b : ℕ) : acceptedThrough b ⊆ acceptedThrough (b + 1) := by
  intro x hx
  rw [acceptedThrough]
  by_cases hc : (acceptedThrough b).all (fun y => Ω (y + (b + 1)) == Ω y + Ω (b + 1)) <;>
    simp [hc, hx]

private lemma mono {b c : ℕ} (h : b ≤ c) : acceptedThrough b ⊆ acceptedThrough c := by
  induction c with
  | zero => simpa [Nat.le_zero.mp h] using fun x hx => hx
  | succ c ih =>
    rcases Nat.lt_or_ge b (c + 1) with hlt | hge
    · exact fun x hx => subset_succ c (ih (by omega) hx)
    · have hbc : b = c + 1 := by omega
      subst hbc
      exact fun x hx => hx

private lemma one_mem {b : ℕ} (hb : 1 ≤ b) : 1 ∈ acceptedThrough b := by
  refine mono hb ?_
  rw [acceptedThrough]
  simp [acceptedThrough]

private lemma cond_of_accepted {k : ℕ} (hk : accepted k) (hk1 : 1 ≤ k) :
    ∀ x ∈ acceptedThrough (k - 1), Ω (x + k) = Ω x + Ω k := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  intro x hx
  simp only [Nat.add_sub_cancel] at hx
  have hc : (acceptedThrough b).all (fun y => Ω (y + (b + 1)) == Ω y + Ω (b + 1)) := by
    by_contra hc
    rw [accepted, acceptedThrough] at hk
    simp only [hc] at hk
    have := le_of_mem b _ hk
    omega
  simpa using List.all_eq_true.mp hc x hx

/-- The lower bound of the conjecture, proved: an accepted number above 2 is not 1 and not a
prime, because 1 is accepted and forces `Ω (1 + k) = Ω k`. -/
private lemma two_le_cardFactors {k : ℕ} (hk : accepted k) (hk2 : 2 < k) : 2 ≤ Ω k := by
  have h1 : Ω (1 + k) = Ω 1 + Ω k := cond_of_accepted hk (by omega) 1 (one_mem (by omega))
  have hΩ1 : Ω 1 = 0 := by simp
  rw [hΩ1, Nat.zero_add] at h1
  by_contra hlt
  interval_cases h : Ω k
  · have : k = 0 ∨ k = 1 :=
      ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h
    omega
  · have hkp : k.Prime := (ArithmeticFunction.cardFactors_eq_one_iff_prime).mp h
    have hk1p : (1 + k).Prime := by
      rw [ArithmeticFunction.cardFactors_eq_one_iff_prime.symm]
      omega
    have hodd : k % 2 = 1 := Nat.odd_iff.mp (hkp.odd_of_ne_two (by omega))
    have heven : (1 + k) % 2 = 0 := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hk1p 2 (Nat.dvd_of_mod_eq_zero heven)
    omega

def H1 : Prop := {k : ℕ | OMA.S_oeis_a059363.accepted k}.Infinite

def H2 : Prop := ∀ k : ℕ, OMA.S_oeis_a059363.accepted k → 2 < k →
    ArithmeticFunction.cardFactors k ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059363.main := by
  intro h1 h2 n hn
  have hinf : {k : ℕ | accepted k}.Infinite := h1
  have hmem : ∀ i : ℕ, accepted (Nat.nth accepted i) := fun i => Nat.nth_mem_of_infinite hinf i
  have hmono : StrictMono (Nat.nth accepted) := Nat.nth_strictMono hinf
  have h0 : ¬ accepted 0 := by simp [accepted, acceptedThrough]
  have e0 : 1 ≤ Nat.nth accepted 0 := by
    rcases Nat.eq_zero_or_pos (Nat.nth accepted 0) with h | h
    · exact absurd (h ▸ hmem 0) h0
    · exact h
  have e1 : Nat.nth accepted 0 < Nat.nth accepted 1 := hmono (by omega)
  have e2 : Nat.nth accepted 1 < Nat.nth accepted 2 := hmono (by omega)
  have e3 : Nat.nth accepted 2 ≤ Nat.nth accepted (n - 1) := hmono.monotone (by omega)
  have hge : 2 < a n := by
    simp only [a]
    omega
  exact le_antisymm (h2 _ (hmem (n - 1)) hge) (two_le_cardFactors (hmem (n - 1)) hge)

end OMA.R_oeis_a059363_R1
