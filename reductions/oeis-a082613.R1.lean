import OMAStatements.S_oeis_a082613

-- Reduction oeis-a082613.R1 of A082613: Smallest palindrome divisible by an n-th power.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Mirroring the digits of 2^n around a block of zeros gives a positive multiple
of 2^n below 25^n for n ≥ 11. Therefore an odd prime base at least 25 cannot
beat the smallest even-base palindrome. After checking n < 11, two comparisons
remain: base 3, and the prime bases from 5 to 23.
-/

namespace OMA.R_oeis_a082613_R1

open OMA.S_oeis_a082613

/-- Comparison with multiples of powers of 3. -/
def H1 : Prop :=
  ∀ n ≥ 11, ∀ P : ℕ, 0 < P → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ P

/-- Comparison with the other odd prime bases below the cutoff. -/
def H2 : Prop :=
  ∀ n ≥ 11, ∀ p : ℕ, p.Prime → 5 ≤ p → p < 25 →
    ∀ P : ℕ, 0 < P → IsDecimalPalindrome P → p ^ n ∣ P →
      ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ P

-- These witnesses settle the small exponents when the only possible
-- competing base is 3. The kernel also checks the bounded comparison.
lemma small_witness {n : ℕ} (hn : n < 11) :
    ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ 5 ^ n ∧
      Q ≤ 3 ^ n * 9 ∧
      ∀ k : Fin 9, 0 < (k : ℕ) → 3 ^ n * (k : ℕ) < Q →
        ¬ IsDecimalPalindrome (3 ^ n * (k : ℕ)) := by
  let witnesses : List ℕ := [1, 2, 4, 8, 272, 2112, 2112, 4224, 8448, 44544, 405504]
  refine ⟨witnesses[n]?.getD 1, ?_⟩
  unfold IsDecimalPalindrome
  interval_cases n <;> decide

lemma compare_small {n p P : ℕ} (hn : n < 11) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hP : 0 < P) (hpal : IsDecimalPalindrome P) (hdvd : p ^ n ∣ P) :
    ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ P := by
  obtain ⟨Q, hQ, hQpal, hQdvd, hfive, hnine, hsmall⟩ := small_witness hn
  refine ⟨Q, hQ, hQpal, hQdvd, ?_⟩
  by_cases hp5 : 5 ≤ p
  · exact hfive.trans ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hdvd))
  have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  obtain rfl : p = 3 := by omega
  by_contra h
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra hzero
    simp [show k = 0 by omega] at hk
    omega
  have hk9 : k < 9 := by
    by_contra hlarge
    have hm := Nat.mul_le_mul_left (3 ^ n) (show 9 ≤ k by omega)
    omega
  apply hsmall ⟨k, hk9⟩ hkpos
  · exact hk ▸ (Nat.lt_of_not_ge h)
  · exact hk ▸ hpal

lemma mirrored_multiple {n : ℕ} (hn : 0 < n) :
    ∃ P : ℕ, 0 < P ∧ IsDecimalPalindrome P ∧ 2 ^ n ∣ P ∧ P < 10 * 20 ^ n := by
  let digits := Nat.digits 10 (2 ^ n)
  let padding := List.replicate (n - digits.length) 0
  let word := (digits ++ padding) ++ digits.reverse
  let P : ℕ := Nat.ofDigits 10 word
  have hlength : digits.length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      (Nat.pow_lt_pow_left (by decide : 2 < 10) hn.ne')
  have hleft : (digits ++ padding).length = n := by
    simp only [padding, List.length_append, List.length_replicate]
    omega
  have hval : P = 2 ^ n + 10 ^ n * Nat.ofDigits 10 digits.reverse := by
    change Nat.ofDigits 10 ((digits ++ padding) ++ digits.reverse) = _
    rw [Nat.ofDigits_append, hleft, show padding = List.replicate (n - digits.length) 0 from rfl,
      Nat.ofDigits_append_replicate_zero, show digits = Nat.digits 10 (2 ^ n) from rfl,
      Nat.ofDigits_digits]
  have hword : ∀ d ∈ word, d < 10 := by
    intro d hd
    simp only [word, List.mem_append, List.mem_reverse, padding, List.mem_replicate] at hd
    rcases hd with (hd | ⟨_, rfl⟩) | hd
    · exact Nat.digits_lt_base (by decide) hd
    · decide
    · exact Nat.digits_lt_base (by decide) hd
  have hhead : (2 : ℕ) ^ n % 10 ≠ 0 := by
    intro h
    have hfive : 5 ∣ (2 : ℕ) ^ n := dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_of_mod_eq_zero h)
    exact (by decide : ¬ 5 ∣ (2 : ℕ)) (Nat.prime_five.dvd_of_dvd_pow hfive)
  have hlast : ∀ h : word ≠ [], word.getLast h ≠ 0 := by
    intro h
    have hreverse : digits.reverse =
        (Nat.digits 10 (2 ^ n / 10)).reverse ++ [2 ^ n % 10] := by
      rw [show digits = 2 ^ n % 10 :: Nat.digits 10 (2 ^ n / 10) from
        Nat.digits_def' (by decide) (by positivity), List.reverse_cons]
    have hshape : word =
        ((digits ++ padding) ++ (Nat.digits 10 (2 ^ n / 10)).reverse) ++ [2 ^ n % 10] := by
      simp [word, hreverse, List.append_assoc]
    simpa [hshape, List.getLast_append_singleton] using hhead
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hval]
    positivity
  · unfold IsDecimalPalindrome
    rw [Nat.digits_ofDigits 10 (by decide) word hword hlast]
    simp [word, padding, List.reverse_append, List.reverse_replicate, List.append_assoc]
  · rw [hval]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) n) _)
  · have hbound : P < 10 ^ word.length := Nat.ofDigits_lt_base_pow_length (by decide) hword
    refine hbound.trans_le ?_
    have hlen : word.length = n + digits.length := by
      change ((digits ++ padding) ++ digits.reverse).length = _
      rw [List.length_append, hleft, List.length_reverse]
    rw [hlen, pow_add]
    calc
      10 ^ n * 10 ^ digits.length ≤ 10 ^ n * (10 * 2 ^ n) :=
        Nat.mul_le_mul_left _ (Nat.base_pow_length_digits_le _ _ (by decide) (by positivity))
      _ = 10 * 20 ^ n := by
        rw [show (20 : ℕ) = 10 * 2 by decide, mul_pow]
        ring

lemma bound_large {n : ℕ} (hn : 11 ≤ n) : 10 * 20 ^ n ≤ 25 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082613.main := by
  intro hthree hintermediate n
  classical
  have hexists : ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ 25 ^ n := by
    by_cases hn : n < 11
    · obtain ⟨Q, hp, hpal, hdiv, hbound, _⟩ := small_witness hn
      exact ⟨Q, hp, hpal, hdiv, hbound.trans (Nat.pow_le_pow_left (by decide) n)⟩
    · obtain ⟨Q, hp, hpal, hdiv, hbound⟩ := mirrored_multiple (n := n) (by omega)
      exact ⟨Q, hp, hpal, hdiv, hbound.le.trans (bound_large (by omega))⟩
  obtain ⟨T, hTpos, hTpal, hTdvd, hTbound⟩ := hexists
  have hnonempty : ∃ Q, IsCandidate n Q := ⟨T, hTpos, hTpal, 2, le_rfl, hTdvd⟩
  let P := Nat.find hnonempty
  have hcandidate : IsCandidate n P := Nat.find_spec hnonempty
  have hleast : IsLeast {Q : ℕ | IsCandidate n Q} P :=
    ⟨hcandidate, fun _ hQ => Nat.find_min' hnonempty hQ⟩
  refine ⟨P, hleast, ?_⟩
  by_contra hnot
  obtain ⟨hPpos, hPpal, m, hm, hmdiv⟩ := hcandidate
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have hpdiv : p ^ n ∣ P := (pow_dvd_pow_of_dvd hpm _).trans hmdiv
  have hp2 : p ≠ 2 := fun h => hnot (h ▸ hpdiv)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hcompare : ∃ Q : ℕ, 0 < Q ∧ IsDecimalPalindrome Q ∧ 2 ^ n ∣ Q ∧ Q ≤ P := by
    by_cases hn : n < 11
    · exact compare_small hn hp hp3 hPpos hPpal hpdiv
    by_cases hlarge : 25 ≤ p
    · exact ⟨T, hTpos, hTpal, hTdvd,
        hTbound.trans ((Nat.pow_le_pow_left hlarge n).trans (Nat.le_of_dvd hPpos hpdiv))⟩
    by_cases hthree' : p = 3
    · exact hthree n (by omega) P hPpos hPpal (hthree' ▸ hpdiv)
    have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    exact hintermediate n (by omega) p hp (by omega) (by omega) P hPpos hPpal hpdiv
  obtain ⟨Q, hQpos, hQpal, hQdvd, hQP⟩ := hcompare
  have hPQ : P ≤ Q := hleast.2 (show IsCandidate n Q from ⟨hQpos, hQpal, 2, le_rfl, hQdvd⟩)
  exact hnot ((le_antisymm hQP hPQ) ▸ hQdvd)

end OMA.R_oeis_a082613_R1
