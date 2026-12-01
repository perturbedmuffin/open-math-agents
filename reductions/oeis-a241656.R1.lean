import OMAStatements.S_oeis_a241656

namespace OMA.R_oeis_a241656_R1

open OMA.S_oeis_a241656

/-- On twice a prime, the only possible shared-prime representation uses twice
the sum of 2 and p - 2. Isolate the case where this construction is unavailable. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 < p → ¬ (p - 2).Prime →
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ Odd a ∧ Odd b ∧ 2 * p = a + b

/-- For composite m, dividing 2 * m by an odd prime divisor of m gives an even
Goldbach input. The remaining case lacks a prime-sum representation of every
prime quotient and therefore requires coprime summands. -/
def H2 : Prop :=
  ∀ m : ℕ, 11 < m → ¬ m.Prime →
    (∀ p a b : ℕ, p.Prime → a.Prime → b.Prime → 2 * m ≠ p * (a + b)) →
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ Nat.Coprime a b ∧ 2 * m = a + b

lemma of_scaled_prime_sum {n p a b : ℕ} (hp : p.Prime) (ha : a.Prime)
    (hb : b.Prime) (h : n = p * (a + b)) : IsSumOfTwoSemiprimes n :=
  ⟨p * a, p * b, ⟨p, a, hp, ha, rfl⟩, ⟨p, b, hp, hb, rfl⟩, h.trans (Nat.mul_add p a b)⟩

lemma small_semiprime {x : ℕ} (hx : IsSemiprime x) (hbound : x ≤ 22) :
    x = 4 ∨ x = 6 ∨ x = 9 ∨ x = 10 ∨ x = 14 ∨ x = 15 ∨ x = 21 ∨ x = 22 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hx
  have hp_bound := Nat.mul_le_mul_left p hq.two_le
  have hq_bound := Nat.mul_le_mul_right q hp.two_le
  have checked : ∀ p q : Fin 12, p.val.Prime → q.val.Prime → p.val * q.val ≤ 22 →
      p.val * q.val = 4 ∨ p.val * q.val = 6 ∨ p.val * q.val = 9 ∨ p.val * q.val = 10 ∨
      p.val * q.val = 14 ∨ p.val * q.val = 15 ∨ p.val * q.val = 21 ∨ p.val * q.val = 22 := by
    decide
  exact checked ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hbound

lemma representable_small {n : ℕ} (hn : Even n) (hlo : 6 < n) (hhi : n < 22) :
    IsSumOfTwoSemiprimes n := by
  obtain ⟨k, hk⟩ := hn
  have hcases : n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨
      n = 16 ∨ n = 18 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_scaled_prime_sum Nat.prime_two Nat.prime_two Nat.prime_two rfl
  · exact of_scaled_prime_sum Nat.prime_two Nat.prime_two Nat.prime_three rfl
  · exact of_scaled_prime_sum Nat.prime_two Nat.prime_three Nat.prime_three rfl
  · exact of_scaled_prime_sum Nat.prime_two Nat.prime_two (by decide : Nat.Prime 5) rfl
  · exact of_scaled_prime_sum Nat.prime_two Nat.prime_three (by decide : Nat.Prime 5) rfl
  · exact of_scaled_prime_sum Nat.prime_three Nat.prime_three Nat.prime_three rfl
  · exact of_scaled_prime_sum Nat.prime_two (by decide : Nat.Prime 5) (by decide : Nat.Prime 5) rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241656.main := by
  intro primeCase compositeCase
  have above : ∀ n : ℕ, Even n → 22 < n → IsSumOfTwoSemiprimes n := by
    intro n hn hlarge
    obtain ⟨m, hm⟩ := hn
    rw [← two_mul m] at hm
    subst n
    have hsize : 11 < m := by omega
    by_cases hprime : m.Prime
    · by_cases htwin : (m - 2).Prime
      · exact of_scaled_prime_sum Nat.prime_two Nat.prime_two htwin (by omega)
      · obtain ⟨a, b, ha, hb, _, _, hab⟩ := primeCase m hprime hsize htwin
        exact ⟨a, b, ha, hb, hab⟩
    · by_cases hshared : ∃ p a b : ℕ, p.Prime ∧ a.Prime ∧ b.Prime ∧ 2 * m = p * (a + b)
      · obtain ⟨p, a, b, hp, ha, hb, hab⟩ := hshared
        exact of_scaled_prime_sum hp ha hb hab
      · have hnone : ∀ p a b : ℕ, p.Prime → a.Prime → b.Prime → 2 * m ≠ p * (a + b) :=
          fun p a b hp ha hb hab => hshared ⟨p, a, b, hp, ha, hb, hab⟩
        obtain ⟨a, b, ha, hb, _, hab⟩ := compositeCase m hsize hprime hnone
        exact ⟨a, b, ha, hb, hab⟩
  refine ⟨above, ?_⟩
  intro n hn hpos
  constructor
  · intro hnone
    have hhi : n ≤ 22 := by
      by_contra! hlarge
      exact hnone (above n hn hlarge)
    by_cases h22 : n = 22
    · exact Or.inr (Or.inr (Or.inr h22))
    have hlo : n ≤ 6 := by
      by_contra! hlarge
      exact hnone (representable_small hn hlarge (by omega))
    obtain ⟨k, hk⟩ := hn
    omega
  · intro hex ⟨a, b, ha, hb, hab⟩
    have ha_small := small_semiprime ha (by omega)
    have hb_small := small_semiprime hb (by omega)
    omega

end OMA.R_oeis_a241656_R1
