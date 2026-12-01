import OMAStatements.S_oeis_a332223

namespace OMA.R_oeis_a332223_R2

open OMA.S_oeis_a332223

/-- Exclude an even quotient when the unary-encoded integer is a square. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 < n → U n = r ^ 2 → ¬ (2 * n ∣ a n)

/-- Exclude an even quotient when that integer is twice a square. -/
def H2 : Prop :=
  ∀ n r : ℕ, 1 < n → U n = 2 * r ^ 2 → ¬ (2 * n ∣ a n)

/-- A zero low bit raises the prime index of every factor in the decoding. -/
lemma decoding_odd_of_even {m : ℕ} (hm : Even m) : Odd (D (1 + m)) := by
  have hbit : m.testBit 0 = false := by
    rw [← Nat.mod_two_eq_zero_iff_testBit_zero]
    exact Nat.even_iff.mp hm
  rw [D, show 1 + m - 1 = m by omega]
  refine Finset.prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one ?_
  intro i hi
  have htrue := (Finset.mem_filter.mp hi).2
  have hi0 : 0 < i := by
    by_contra! hz
    have e : i = 0 := by omega
    rw [e, hbit] at htrue
    contradiction
  have hcount : 0 < zerosBelow m i :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hbit⟩⟩
  have hindex := Nat.add_two_le_nth_prime (zerosBelow m i)
  exact (Nat.prime_nth_prime _).odd_of_ne_two (by omega)

/-- The odd divisors are precisely the divisors of the odd part, so an odd
divisor sum forces each prime exponent in the odd part to be even. -/
lemma square_or_twice_square_of_odd_divisor_sum {m : ℕ}
    (hodd : Odd (∑ d ∈ m.divisors, d)) :
    (∃ r : ℕ, m = r ^ 2) ∨ (∃ r : ℕ, m = 2 * r ^ 2) := by
  have hm : m ≠ 0 := by
    intro hz
    simp [hz] at hodd
  obtain ⟨k, w, hw, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hw0 : w ≠ 0 := by
    intro hz
    exact hm (by simp [hsplit, hz])
  have hfilter : (m.divisors.filter Odd) = w.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hdo⟩
      refine ⟨(hdo.coprime_two_right.pow_right k).dvd_of_dvd_mul_left ?_, hw0⟩
      simpa only [hsplit] using hd
    · rintro ⟨hd, _⟩
      have hwm : w ∣ m := ⟨2 ^ k, by rw [hsplit, mul_comm]⟩
      refine ⟨⟨hd.trans hwm, hm⟩, ?_⟩
      rcases Nat.even_or_odd d with he | ho
      · exact (Nat.not_even_iff_odd.mpr hw (even_iff_two_dvd.mpr (he.two_dvd.trans hd))).elim
      · exact ho
  have hcard : Odd w.divisors.card := by
    rw [← hfilter]
    exact (Finset.odd_sum_iff_odd_card_odd (fun d => d)).mp hodd
  rw [Nat.card_divisors hw0] at hcard
  have hpow (p : ℕ) (hp : p ∈ w.primeFactors) : Even (w.factorization p) := by
    rcases Nat.even_or_odd (w.factorization p) with he | ho
    · exact he
    · obtain ⟨j, hj⟩ := ho
      have he : Even (w.factorization p + 1) := ⟨j + 1, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hcard (even_iff_two_dvd.mpr
        (he.two_dvd.trans (Finset.dvd_prod_of_mem (w.factorization · + 1) hp)))).elim
  let t : ℕ := ∏ p ∈ w.primeFactors, p ^ (w.factorization p / 2)
  have hwsq : w = t ^ 2 := by
    calc
      w = ∏ p ∈ w.primeFactors, p ^ w.factorization p :=
        Nat.prod_primeFactors_pow_factorization hw0
      _ = t ^ 2 := by
        change _ = (∏ p ∈ w.primeFactors, p ^ (w.factorization p / 2)) ^ 2
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← pow_mul]
        congr 1
        obtain ⟨j, hj⟩ := hpow p hp
        omega
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · left
    refine ⟨2 ^ q * t, ?_⟩
    rw [hsplit, hwsq, show k = q * 2 by omega, pow_mul, mul_pow]
  · right
    refine ⟨2 ^ q * t, ?_⟩
    rw [hsplit, hwsq, show k = q * 2 + 1 by omega, pow_succ, pow_mul, mul_pow]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332223.main := by
  intro hSquare hTwice n hn hdiv
  by_cases hOne : n = 1
  · subst n
    norm_num [a] at hdiv
  have hn' : 1 < n := by omega
  rcases Nat.even_or_odd (∑ d ∈ (U n).divisors, d) with he | ho
  · have ht : 2 ∣ a n := (show 2 ∣ 2 * n from ⟨n, rfl⟩).trans hdiv
    rw [a, if_neg hOne] at ht
    exact Nat.not_even_iff_odd.mpr (decoding_odd_of_even he) (even_iff_two_dvd.mpr ht)
  · obtain ⟨r, hr⟩ | ⟨r, hr⟩ := square_or_twice_square_of_odd_divisor_sum ho
    · exact hSquare n r hn' hr hdiv
    · exact hTwice n r hn' hr hdiv

end OMA.R_oeis_a332223_R2
