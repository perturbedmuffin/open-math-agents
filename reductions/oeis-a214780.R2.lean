import OMAStatements.S_oeis_a214780

namespace OMA.R_oeis_a214780_R2

open OMA.S_oeis_a214780
open Filter Topology MeasureTheory

/-- Cramér's bound on the gap following the nth prime. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, p (n + 1) - p n ≤ C * (Real.log (p n)) ^ 2

/-- The logarithmic-integral form of the prime number theorem at prime endpoints. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => (∫ x in (2 : ℝ)..p N, (Real.log x)⁻¹) / (N : ℝ))
    atTop (𝓝 1)

lemma log_difference_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧
      Real.log b - Real.log a ≤ (b - a) / a := by
  have hb := ha.trans_le hab
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlo hhi
  constructor
  · calc
      (b - a) / b = 1 - (b / a)⁻¹ := by
        rw [inv_div]
        field_simp
      _ ≤ _ := hlo
  · calc
      _ ≤ b / a - 1 := hhi
      _ = (b - a) / a := by field_simp

lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (Real.log x)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  have hx' : 1 < x := ha.trans_le hx.1
  exact ((Real.continuousAt_log (zero_lt_one.trans hx').ne').inv₀
    (Real.log_pos hx').ne').continuousWithinAt

lemma integral_error {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hl : 1 ≤ Real.log a) :
    |a * (Real.log b - Real.log a) / Real.log a -
      (∫ x in a..b, (Real.log x)⁻¹)| ≤ (b - a) ^ 2 / a := by
  let gap := b - a
  let leftLog := Real.log a
  let rightLog := Real.log b
  let logGap := rightLog - leftLog
  let segment := ∫ x in a..b, (Real.log x)⁻¹
  change |a * logGap / leftLog - segment| ≤ gap ^ 2 / a
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hgap : 0 ≤ gap := sub_nonneg.mpr hab
  have hlogs : leftLog ≤ rightLog := Real.log_le_log ha0 hab
  have hl0 : 0 < leftLog := zero_lt_one.trans_le hl
  have hr0 : 0 < rightLog := hl0.trans_le hlogs
  have hlogGap : 0 ≤ logGap := sub_nonneg.mpr hlogs
  have hbound : gap / b ≤ logGap ∧ logGap ≤ gap / a := log_difference_bounds ha0 hab
  have hgapLog : gap * logGap ≤ gap ^ 2 / a := calc
    _ ≤ gap * (gap / a) := mul_le_mul_of_nonneg_left hbound.2 hgap
    _ = _ := by ring
  have he0 : 0 ≤ gap ^ 2 / a := div_nonneg (sq_nonneg _) ha0.le
  have hy_hi : a * logGap / leftLog ≤ gap / leftLog := by
    apply (div_le_div_iff_of_pos_right hl0).mpr
    simpa only [mul_comm logGap a] using (le_div_iff₀ ha0).mp hbound.2
  have hy_lo : gap / leftLog - gap ^ 2 / a ≤ a * logGap / leftLog := by
    have hb_mul := (div_le_iff₀ hb0).mp hbound.1
    have hgap_sub : gap - a * logGap ≤ gap * logGap := by
      dsimp [gap] at hb_mul ⊢
      nlinarith only [hb_mul]
    have hdiv := (div_le_div_of_nonneg_right (hgap_sub.trans hgapLog) hl0.le).trans
      (div_le_self he0 hl)
    rw [sub_div] at hdiv
    linarith only [hdiv]
  have hIntegrable := intervalIntegrable_inv_log ha hab
  have hI_hi : segment ≤ gap / leftLog := by
    have h := intervalIntegral.integral_mono_on (g := fun _ : ℝ => leftLog⁻¹)
      hab hIntegrable intervalIntegrable_const (fun x hx => by
        have hax := Real.log_le_log ha0 hx.1
        simpa only [one_div] using one_div_le_one_div_of_le hl0 hax)
    simpa only [segment, intervalIntegral.integral_const, smul_eq_mul, gap, div_eq_mul_inv] using h
  have hI_lower : gap / rightLog ≤ segment := by
    have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => rightLog⁻¹)
      hab intervalIntegrable_const hIntegrable (fun x hx => by
        have hx0 : 0 < x := ha0.trans_le hx.1
        have hlx : 0 < Real.log x := Real.log_pos (ha.trans_le hx.1)
        simpa only [one_div] using one_div_le_one_div_of_le hlx (Real.log_le_log hx0 hx.2))
    simpa only [segment, intervalIntegral.integral_const, smul_eq_mul, gap, div_eq_mul_inv] using h
  have hI_lo : gap / leftLog - gap ^ 2 / a ≤ segment := by
    have he : gap / leftLog - gap / rightLog = gap * logGap / (leftLog * rightLog) := by
      dsimp only [logGap]
      field_simp
    have hprod : 1 ≤ leftLog * rightLog :=
      one_le_mul_of_one_le_of_one_le hl (hl.trans hlogs)
    have hsub : gap / leftLog - gap / rightLog ≤ gap ^ 2 / a :=
      he.le.trans ((div_le_self (mul_nonneg hgap hlogGap) hprod).trans hgapLog)
    linarith only [hI_lower, hsub]
  exact abs_le.mpr ⟨by linarith only [hy_lo, hI_hi], by linarith only [hy_hi, hI_lo]⟩

lemma prime_two_le (n : ℕ) : 2 ≤ p n := by
  unfold p
  exact_mod_cast (Nat.prime_nth_prime n).two_le

lemma p_monotone : Monotone p := by
  intro a b hab
  unfold p
  exact_mod_cast (Nat.nth_monotone Nat.infinite_setOfPred_prime) hab

lemma p_tendsto : Tendsto p atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  unfold p
  exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)

lemma y_eq_log_difference (n : ℕ) :
    y n = p n * (Real.log (p (n + 1)) - Real.log (p n)) / Real.log (p n) := by
  have h : Real.log (p n) ≠ 0 := (Real.log_pos (lt_of_lt_of_le (by norm_num) (prime_two_le n))).ne'
  unfold y
  field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214780.main := by
  rintro ⟨C, _, hC⟩ hPNT
  have hp1 (n : ℕ) : 1 < p n := lt_of_lt_of_le (by norm_num) (prime_two_le n)
  have hp0 (n : ℕ) : 0 < p n := zero_lt_one.trans (hp1 n)
  have hlog0 (n : ℕ) : 0 < Real.log (p n) := Real.log_pos (hp1 n)
  have hstep (n : ℕ) : p n ≤ p (n + 1) := p_monotone (Nat.le_succ n)
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩, ?_⟩
  · filter_upwards [hC] with n hn
    have hbounds := log_difference_bounds (hp0 n) (hstep n)
    have hlog := Real.log_le_log (hp0 n) (hstep n)
    rw [y_eq_log_difference]
    simp only [Real.norm_eq_abs, abs_of_pos (hlog0 n),
      abs_of_nonneg (div_nonneg (mul_nonneg (hp0 n).le (sub_nonneg.mpr hlog)) (hlog0 n).le)]
    apply (div_le_iff₀ (hlog0 n)).mpr
    calc
      _ ≤ p n * ((p (n + 1) - p n) / p n) := mul_le_mul_of_nonneg_left hbounds.2 (hp0 n).le
      _ = p (n + 1) - p n := by field_simp [(hp0 n).ne'] <;> ring
      _ ≤ C * (Real.log (p n)) ^ 2 := hn
      _ = _ := by ring
  · let segment (n : ℕ) := ∫ x in p n..p (n + 1), (Real.log x)⁻¹
    have hLogTop : Tendsto (fun n => Real.log (p n)) atTop atTop :=
      Real.tendsto_log_atTop.comp p_tendsto
    have hLarge := (tendsto_atTop.1 hLogTop) 1
    let errorBound (n : ℕ) := C ^ 2 * (Real.log (p n)) ^ 4 / p n
    have hSmall : Tendsto errorBound atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (Real.log (p n)) ^ 4 / p n) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp p_tendsto
      simpa only [errorBound, mul_zero, ← mul_div_assoc] using h.const_mul (C ^ 2)
    have hAbs : ∀ᶠ n in atTop, |y n - segment n| ≤ errorBound n := by
      filter_upwards [hC, hLarge] with n hn hnl
      rw [y_eq_log_difference]
      apply (integral_error (hp1 n) (hstep n) hnl).trans
      apply (div_le_div_iff_of_pos_right (hp0 n)).mpr
      calc
        _ ≤ (C * (Real.log (p n)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr (hstep n)) hn 2
        _ = _ := by ring
    have hError : Tendsto (fun n => y n - segment n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hSmall.neg) hSmall
      · exact hAbs.mono fun n hn => (abs_le.mp hn).1
      · exact hAbs.mono fun n hn => (abs_le.mp hn).2
    have hSum (N : ℕ) :
        (∑ n ∈ Finset.range N, segment n) = ∫ x in (2 : ℝ)..p N, (Real.log x)⁻¹ := by
      induction N with
      | zero => simp [p, Nat.nth_prime_zero_eq_two]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_inv_log (by norm_num) (prime_two_le N))
          (intervalIntegrable_inv_log (hp1 N) (hstep N))
    have hAvg : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (y n - segment n)) / (N : ℝ))
        atTop (𝓝 0) := hError.cesaro.congr fun N => by rw [div_eq_mul_inv, mul_comm]
    change Tendsto (fun N : ℕ => (∫ x in (2 : ℝ)..p N, (Real.log x)⁻¹) / (N : ℝ))
      atTop (𝓝 1) at hPNT
    have hTotal := hAvg.add hPNT
    rw [zero_add] at hTotal
    refine hTotal.congr fun N => ?_
    rw [Finset.sum_sub_distrib, hSum]
    ring

end OMA.R_oeis_a214780_R2
