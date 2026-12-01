import OMAStatements.S_oeis_a080469

namespace OMA.R_oeis_a080469_R1

open Nat

-- The two local criteria are due to Guedes and Machado, Corollary 3.2
-- of Structured Solutions of Prime-Base Binomial Congruences, arXiv:2606.30232.

/-- The ternary digit sum of twice the lower argument controls the
divisibility of this binomial coefficient by any power of three. -/
def H1 : Prop :=
  ∀ e m : ℕ, (3 ^ e ∣ (3 * m).choose m) ↔ 2 * e ≤ (Nat.digits 3 (2 * m)).sum

/-- The normalized binomial difference has a non-three prime divisor
passing the ternary digit-sum test for arbitrarily large exponents. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k p : ℕ, B < k ∧ p.Prime ∧ p ≠ 3 ∧
    (3 ^ (k + 1)).choose (3 ^ k) ≡ 3 ^ (3 ^ k) [MOD p] ∧
    2 * k ≤ (Nat.digits 3 (2 * p)).sum

lemma digit_sum_shift (k p : ℕ) (hp : 0 < p) :
    (Nat.digits 3 (2 * (3 ^ k * p))).sum = (Nat.digits 3 (2 * p)).sum := by
  rw [show 2 * (3 ^ k * p) = 3 ^ k * (2 * p) by ring,
    Nat.digits_base_pow_mul (by decide : 1 < (3 : ℕ)) (show 0 < 2 * p by omega)]
  simp

/-- Lucas and the Frobenius identity remove the variable prime from
the binomial arguments and the power exponent modulo that prime. -/
lemma prime_modulus {k p : ℕ} (hp : p.Prime) :
    ((3 * (3 ^ k * p)).choose (3 ^ k * p) ≡ 3 ^ (3 ^ k * p) [MOD p]) ↔
      (3 ^ (k + 1)).choose (3 ^ k) ≡ 3 ^ (3 ^ k) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hbinom :
      (3 * (3 ^ k * p)).choose (3 ^ k * p) ≡ (3 ^ (k + 1)).choose (3 ^ k) [MOD p] := by
    simpa only [pow_succ', mul_assoc, mul_left_comm, mul_comm] using
      (Choose.choose_mul_mul_modEq_choose_nat (p := p)
        (a := 3 ^ (k + 1)) (b := 3 ^ k))
  have hpower : 3 ^ (3 ^ k * p) ≡ 3 ^ (3 ^ k) [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, mul_comm, pow_mul,
      ZMod.pow_card]
  exact ⟨fun h => hbinom.symm.trans (h.trans hpower),
    fun h => hbinom.trans (h.trans hpower.symm)⟩

/-- The prime and prime-power congruences combine by the Chinese remainder theorem. -/
lemma structured_criterion (hDigits : H1) {k p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ((3 * (3 ^ k * p)).choose (3 ^ k * p) ≡ 3 ^ (3 ^ k * p) [MOD 3 ^ k * p]) ↔
      ((3 ^ (k + 1)).choose (3 ^ k) ≡ 3 ^ (3 ^ k) [MOD p]) ∧
        2 * k ≤ (Nat.digits 3 (2 * p)).sum := by
  have hkpow : k < (3 : ℕ) ^ k :=
    k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) k)
  have hkm : k ≤ 3 ^ k * p :=
    hkpow.le.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have hpow : 3 ^ (3 ^ k * p) ≡ 0 [MOD 3 ^ k] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 hkm)
  have hcop : (3 ^ k).Coprime p :=
    ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)).pow_left k
  have hmodThree :
      ((3 * (3 ^ k * p)).choose (3 ^ k * p) ≡ 3 ^ (3 ^ k * p) [MOD 3 ^ k]) ↔
        2 * k ≤ (Nat.digits 3 (2 * p)).sum := by
    rw [show _ ↔ (3 * (3 ^ k * p)).choose (3 ^ k * p) ≡ 0 [MOD 3 ^ k] from
      ⟨fun h => h.trans hpow, fun h => h.trans hpow.symm⟩, Nat.modEq_zero_iff_dvd]
    rw [hDigits, digit_sum_shift k p hp.pos]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, hmodThree, prime_modulus hp, and_comm]

/-- The binomial at a pure power of three has only one factor of three. -/
lemma pure_power_binom_not_nine (hDigits : H1) (k : ℕ) :
    ¬ 9 ∣ (3 * 3 ^ k).choose (3 ^ k) := by
  intro h
  have hs := (hDigits 2 (3 ^ k)).mp h
  rw [← mul_one (3 ^ k), digit_sum_shift k 1 (by decide)] at hs
  have hsmall : (Nat.digits 3 (2 * 1)).sum = 2 := by decide
  omega

lemma pure_power_not_solution (hDigits : H1) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((3 * 3 ^ k).choose (3 ^ k) ≡ 3 ^ (3 ^ k) [MOD 3 ^ k]) := by
  intro h
  have hkpow : k ≤ (3 : ℕ) ^ k :=
    k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  have hzero : 3 ^ (3 ^ k) ≡ 0 [MOD 9] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 (hk.trans hkpow))
  exact pure_power_binom_not_nine hDigits k
    (Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (pow_dvd_pow 3 hk)).trans hzero))

lemma normalized_values_differ (hDigits : H1) {k : ℕ} (hk : 1 ≤ k) :
    (3 ^ (k + 1)).choose (3 ^ k) ≠ 3 ^ (3 ^ k) := by
  intro h
  have hpow : 2 ≤ (3 : ℕ) ^ k := Nat.one_lt_pow (by omega) (by decide)
  apply pure_power_binom_not_nine hDigits k
  rw [← pow_succ', h]
  exact pow_dvd_pow 3 hpow

/-- Each bounded set of exponents gives only finitely many possible solutions,
since its normalized differences are nonzero. -/
lemma factors_unbounded_of_infinite (hDigits : H1)
    (hInfinite : type_of% @OMA.S_oeis_a080469.main) : H2 := by
  intro B
  let diff : ℕ → ℤ := fun k => ((3 ^ (3 ^ k) : ℕ) : ℤ) - ((3 ^ (k + 1)).choose (3 ^ k) : ℕ)
  let M := (Finset.range (B + 1)).sup fun k => 3 ^ k * (diff k).natAbs
  obtain ⟨m, hm, hmB⟩ := hInfinite.exists_gt M
  obtain ⟨_, _, hmod, k, hk, p, hp, rfl⟩ := hm
  have hp3 : p ≠ 3 := by
    rintro rfl
    rw [← pow_succ] at hmod
    exact pure_power_not_solution hDigits (by omega) hmod
  obtain ⟨hpmod, hsum⟩ := (structured_criterion hDigits hp hp3).mp hmod
  refine ⟨k, p, ?_, hp, hp3, hpmod, hsum⟩
  by_contra! hkb
  have hd : diff k ≠ 0 := by
    dsimp [diff]
    exact sub_ne_zero.mpr (by exact_mod_cast (normalized_values_differ hDigits hk).symm)
  have hpl : p ≤ (diff k).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hpmod.dvd hd
  have hs : 3 ^ k * (diff k).natAbs ≤ M :=
    Finset.le_sup (f := fun j => 3 ^ j * (diff j).natAbs)
      (Finset.mem_range.mpr (by omega) : k ∈ Finset.range (B + 1))
  exact hmB.not_ge ((Nat.mul_le_mul_left _ hpl).trans hs)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080469.main := by
  intro hDigits hFactors
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, p, hBk, hp, hp3, hpmod, hsum⟩ := hFactors B
  have hkpow : k < (3 : ℕ) ^ k :=
    k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) k)
  have hpw : 3 ^ k ≤ 3 ^ k * p := Nat.le_mul_of_pos_right _ hp.pos
  have hOne : 1 < (3 : ℕ) ^ k := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨3 ^ k * p, ⟨hOne.trans_le hpw, Nat.not_prime_mul hOne.ne' hp.ne_one,
    (structured_criterion hDigits hp hp3).mpr ⟨hpmod, hsum⟩,
    k, by omega, p, hp, rfl⟩, hBk.trans (hkpow.trans_le hpw)⟩

end OMA.R_oeis_a080469_R1
