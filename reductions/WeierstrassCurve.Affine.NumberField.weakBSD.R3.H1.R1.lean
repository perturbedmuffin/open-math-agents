import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

/-! Mellin continuation from cancellation in the exponential smoothing of
the elliptic Dirichlet coefficients. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

open Filter Topology Asymptotics Set MeasureTheory

/-- Absolute convergence on the half-plane prescribed by Hasse–Weil.
The general number-field statement appears as
`BSDResearch.LSeriesSummable_of_three_halves_lt_re` in the merged rational BSD summability proof. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.re → LSeriesSummable (fun n => (E.LFunction n : ℂ)) s

/-- As the damping tends to zero, the signed sum is smaller than every
fixed positive power of the damping parameter. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (r : ℝ),
    (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n:ℝ)*t) : ℂ))
      =O[𝓝[>] 0] (fun t : ℝ => t^r)

theorem mellin_continuation_of_rapid_decay (a : ℕ → ℂ) (F : ℝ → ℂ)
    (hint : LocallyIntegrableOn F (Ioi 0))
    (hinfty : ∀ r : ℝ, F =O[atTop] (fun t : ℝ => t^r))
    (hzero : ∀ r : ℝ, F =O[𝓝[>] 0] (fun t : ℝ => t^r))
    (hM : ∀ s : ℂ, 3/2 < s.re → mellin F s = Complex.Gamma s * LSeries a s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = LSeries a s := by
  have hd : Differentiable ℂ (mellin F) := by
    intro s
    exact mellin_differentiableAt_of_isBigO_rpow hint (hinfty (-(s.re+1))) (by linarith)
      (hzero (-(s.re-1))) (by linarith)
  have hL := Complex.differentiable_one_div_Gamma.mul hd
  refine ⟨fun s => (Complex.Gamma s)⁻¹ * mellin F s, fun s => (hL.analyticAt s).meromorphicAt,
    fun s hs => ?_⟩
  change (Complex.Gamma s)⁻¹ * mellin F s = LSeries a s
  rw [hM s hs, ← mul_assoc, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by linarith)), one_mul]

lemma mellin_heat_eq_gamma_LSeries {a : ℕ → ℂ} {F : ℝ → ℂ} {s : ℂ}
    (ha0 : a 0 = 0) (hs : 0 < s.re) (has : LSeriesSummable a s)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ a n * (Real.exp (-(n:ℝ)*t) : ℂ)) (F t)) :
    mellin F s = Complex.Gamma s * LSeries a s := by
  have hnorm : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^s.re := by
    have normsum : Summable (fun n ↦ ‖LSeries.term a s n‖) := has.norm
    apply normsum.congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0 <;> simp [hn, ha0]
  have hG := hasSum_mellin (a := a) (p := fun n : ℕ ↦ (n:ℝ))
    (fun n ↦ by by_cases hn : n = 0; exact Or.inl (hn ▸ ha0); right; positivity)
    hs hF hnorm
  have hg : HasSum (fun n : ℕ ↦ Complex.Gamma s * a n / ((n : ℝ) : ℂ)^s)
      (Complex.Gamma s * LSeries a s) := by
    apply (has.hasSum.mul_left (Complex.Gamma s)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn, ha0, mul_div_assoc]
  exact hG.unique hg

private lemma exp_weight_bound {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    Real.exp (-m * d) ≤ (2 / d ^ 2) / m ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (m*d) (mul_nonneg hm.le hd.le) 2
  norm_num at h
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hm)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  nlinarith

private lemma weighted_term {z : ℂ} {m t d : ℝ} (hm : 0 < m) (hd : 0 < d) (ht : d ≤ t) :
    ‖z * (Real.exp (-m * t) : ℂ)‖ ≤ (‖z‖ / m ^ 2) * (2 / d ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-m*t) ≤ Real.exp (-m*d) := Real.exp_le_exp.mpr (by nlinarith)
  calc ‖z‖ * Real.exp (-m*t) ≤ ‖z‖ * ((2/d^2)/m^2) := mul_le_mul_of_nonneg_left (he.trans (exp_weight_bound hm hd)) (norm_nonneg z)
       _ = _ := by ring

lemma heat_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^2)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => a n * (Real.exp (-(n : ℝ)*t) : ℂ))
      (∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (ha.mul_right (2 / t^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  exact weighted_term (by exact_mod_cast hn) ht le_rfl

lemma heat_locallyIntegrable {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) :
    LocallyIntegrableOn (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) (Set.Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  let d := t / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d < t := by dsimp [d]; linarith
  have hc : ContinuousOn (fun u : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*u) : ℂ)) (Set.Ici d) := by
    apply continuousOn_tsum (fun n => by fun_prop) (ha.mul_right (2 / d^2))
    intro n u hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    exact weighted_term (by exact_mod_cast hn) hd hu
  exact (hc.continuousAt (Ici_mem_nhds hd')).continuousWithinAt

lemma heat_exp_decay {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) :
    (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) =O[atTop]
      (fun t : ℝ => Real.exp (-(1/2 : ℝ) * t)) := by
  let B := ∑' n : ℕ, ‖a n‖ / ((n : ℝ)^2)
  refine Asymptotics.IsBigO.of_bound (B * 2) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
  apply tsum_of_norm_bounded (ha.hasSum.mul_right (2 * Real.exp (-(1/2 : ℝ)*t)))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  let m : ℝ := n
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < m := by linarith
  have he : Real.exp (-m*t) ≤ Real.exp (-m*1) * Real.exp (-(1/2 : ℝ)*t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
  have h := exp_weight_bound hp zero_lt_one
  rw [one_pow, div_one] at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖a n‖ * Real.exp (-m * t) ≤ ‖a n‖ * ((2 / m^2) * Real.exp (-(1/2 : ℝ)*t)) := by
         gcongr; exact he.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
       _ = _ := by dsimp [m]; ring

lemma heat_rapid_decay {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) (r : ℝ) :
    (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) =O[atTop]
      (fun t : ℝ => t ^ r) :=
  (heat_exp_decay h0 ha).trans (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ)<1/2) r).isBigO

private lemma summable_weight_two {a : ℕ → ℂ} (h0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^2) := by
  apply ha.norm.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0 <;> simp [hn, h0]

lemma canonical_heat_bounds {a : ℕ → ℂ} (h0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    let F := fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)
    LocallyIntegrableOn F (Set.Ioi 0) ∧
      (∀ r : ℝ, F =O[atTop] (fun t : ℝ => t ^ r)) ∧
      (∀ t > 0, HasSum (fun n : ℕ => a n * (Real.exp (-(n : ℝ)*t) : ℂ)) (F t)) := by
  have hw := summable_weight_two h0 ha
  exact ⟨heat_locallyIntegrable h0 hw, heat_rapid_decay h0 hw, fun _ ht => heat_hasSum h0 hw ht⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro hsum hzero K _ _ _ E _
  let a : ℕ → ℂ := fun n => E.LFunction n
  let F : ℝ → ℂ := fun t => ∑' n : ℕ, a n * (Real.exp (-(n:ℝ)*t) : ℂ)
  have h0 : a 0 = 0 := by simp [a]
  have hs : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s := hsum K E
  obtain ⟨hint, htop, hvalues⟩ := canonical_heat_bounds h0 (hs 2 (by norm_num))
  obtain ⟨L, hm, heq⟩ := mellin_continuation_of_rapid_decay a F
    hint htop (hzero K E) (fun s hs' =>
      mellin_heat_eq_gamma_LSeries h0 (by linarith) (hs s hs') hvalues)
  exact ⟨L, hm, heq⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1
