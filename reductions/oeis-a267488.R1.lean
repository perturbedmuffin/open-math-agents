import OMAStatements.S_oeis_a267488

-- The prime 3 supplies the proposed minimum. The remaining cases use 5 or a larger prime.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a267488_R1

open OMA.S_oeis_a267488
open Filter

/-- Bases above 5 with `b^2 ≡ -1` modulo `5^n` are at least `3^n - 1`. -/
def H1 : Prop :=
  ∀ (n b : ℕ), 3 < n → 5 < b → (5 : ℤ) ^ n ∣ (b : ℤ) ^ 2 + 1 → 3 ^ n - 1 ≤ b

/-- Candidates from primes above 5 satisfy the same lower bound. -/
def H2 : Prop :=
  ∀ (n b p : ℕ), 3 < n → 5 < p → p.Prime → p < b →
    b ^ (p - 1) ≡ 1 [MOD p ^ n] → 3 ^ n - 1 ≤ b

private lemma split_square {p x : ℤ} {n : ℕ} (hp : Prime p) (h₂ : ¬ p ∣ (2 : ℤ))
    (h : p ^ n ∣ x ^ 2 - 1) : p ^ n ∣ x - 1 ∨ p ^ n ∣ x + 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] at h
  by_cases hleft : p ∣ x - 1
  · have hright : ¬ p ∣ x + 1 := by
      intro hright
      have hdiff := dvd_sub hright hleft
      rw [show x + 1 - (x - 1) = 2 by ring] at hdiff
      exact h₂ hdiff
    exact Or.inl (hp.pow_dvd_of_dvd_mul_right n hright h)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left n hleft h)

private lemma linear_root_bound {p n b : ℕ} (hp : 3 ≤ p) (hb : 1 < b)
    (h : (p : ℤ) ^ n ∣ (b : ℤ) - 1 ∨ (p : ℤ) ^ n ∣ (b : ℤ) + 1) : 3 ^ n - 1 ≤ b := by
  have hpow : (3 : ℤ) ^ n ≤ (p : ℤ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_left hp n
  have hle : (3 : ℤ) ^ n ≤ (b : ℤ) + 1 := by
    apply hpow.trans
    rcases h with h | h
    · exact (Int.le_of_dvd (by omega : 0 < (b : ℤ) - 1) h).trans (by omega)
    · exact Int.le_of_dvd (by omega) h
  have hnat : 3 ^ n ≤ b + 1 := by exact_mod_cast hle
  omega

private lemma candidate_at_three {n : ℕ} (hn : 3 < n) :
    1 < 3 ^ n - 1 ∧
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 3 ^ n - 1 ∧ (3 ^ n - 1) ^ (p - 1) ≡ 1 [MOD p ^ n] := by
  have hpow : 9 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ n)
  refine ⟨by omega, 3, by decide, by decide, by omega, ?_⟩
  change (3 ^ n - 1) ^ 2 ≡ 1 [MOD 3 ^ n]
  apply Nat.modEq_of_dvd
  push_cast [Nat.cast_sub (by omega : 1 ≤ 3 ^ n)]
  exact ⟨2 - (3 : ℤ) ^ n, by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267488.main := by
  intro quadratic large
  have exactValue (n : ℕ) (hn : 3 < n) : a n = 3 ^ n - 1 := by
    have hw : 3 ^ n - 1 ∈ {b : ℕ | 1 < b ∧
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < b ∧ b ^ (p - 1) ≡ 1 [MOD p ^ n]} :=
      candidate_at_three hn
    have hmin := Nat.sInf_mem ⟨_, hw⟩
    change 1 < a n ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < a n ∧ (a n) ^ (p - 1) ≡ 1 [MOD p ^ n] at hmin
    refine le_antisymm (Nat.sInf_le hw) ?_
    obtain ⟨hb, p, hp, hpOdd, hpb, heq⟩ := hmin
    have hp_cases : p = 3 ∨ p = 5 ∨ 5 < p := by
      have := hp.two_le
      obtain ⟨k, hk⟩ := hpOdd
      omega
    rcases hp_cases with rfl | rfl | hgt
    · have hDvd : (3 : ℤ) ^ n ∣ (a n : ℤ) ^ 2 - 1 := by
        simpa using heq.symm.dvd
      exact linear_root_bound (p := 3) le_rfl hb
        (split_square (by norm_num) (by norm_num) hDvd)
    · have hDvd : (5 : ℤ) ^ n ∣ ((a n : ℤ) ^ 2) ^ 2 - 1 := by
        simpa only [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using heq.symm.dvd
      rcases split_square (by norm_num) (by norm_num) hDvd with hlinear | hquadratic
      · exact linear_root_bound (p := 5) (by decide) hb
          (split_square (by norm_num) (by norm_num) hlinear)
      · exact quadratic n (a n) hn hpb hquadratic
    · exact large n (a n) p hn hgt hp hpb heq
  refine ⟨exactValue, ?_⟩
  apply (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n =>
    pow_ne_zero n (by norm_num : (3 : ℝ) ≠ 0))).mpr
  have hsmall : Tendsto (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimit : Tendsto (fun n : ℕ => 1 - ((3 : ℝ)⁻¹) ^ n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hsmall
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  change 1 - ((3 : ℝ)⁻¹) ^ n = (a n : ℝ) / (3 : ℝ) ^ n
  have hp : 1 ≤ (3 : ℕ) ^ n := Nat.succ_le_of_lt (by positivity)
  rw [exactValue n (by omega), Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_div, div_self (by positivity), one_div, inv_pow]

end OMA.R_oeis_a267488_R1
