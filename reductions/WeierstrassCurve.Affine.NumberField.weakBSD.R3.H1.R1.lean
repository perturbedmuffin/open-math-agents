import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

/-! A Mellin-transform criterion for the Hasse–Weil L-series over a number field. -/
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

open Filter MeasureTheory Set Asymptotics
open scoped Topology

/-- Absolute convergence of the Hasse–Weil Dirichlet series, on the half-plane of absolute convergence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- At the origin the exponential sum of the elliptic coefficients decays
faster than every power. This is the small-argument arithmetic estimate. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (u : ℝ),
    (fun t : ℝ ↦ ∑' n : ℕ, (E.LFunction (n + 1) : ℂ) *
      (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℂ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ u

lemma heat_weight_summable (a : ℕ → ℂ) (ha : LSeriesSummable a 2) (u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ ↦ ‖a (n + 1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * u)) := by
  have hs : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hh := (summable_nat_add_iff 1).2 ha.norm
    change Summable (fun n : ℕ ↦ ‖LSeries.term a (2 : ℂ) (n+1)‖) at hh
    simpa only [LSeries.norm_term_eq, Nat.succ_ne_zero, if_false, Complex.re_ofNat, Real.rpow_two] using hh
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ (hs.mul_left (2 / u^2))
  intro n
  let x : ℝ := (n+1 : ℕ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow := Real.pow_div_factorial_le_exp (x*u) (mul_nonneg hx.le hu.le) 2
  norm_num at hpow
  have hexp : 0 < Real.exp (x * u) := Real.exp_pos _
  change ‖a (n+1)‖ * Real.exp (-x * u) ≤ (2 / u ^ 2) * (‖a (n+1)‖ / x ^ 2)
  rw [neg_mul, Real.exp_neg]
  calc
    _ ≤ ‖a (n+1)‖ * ((2/u^2) / x^2) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [inv_le_comm₀ hexp (by positivity)]
      field_simp
      rw [mul_comm x u] at hpow
      nlinarith [hpow]
    _ = _ := by ring

lemma heat_continuousOn (a : ℕ → ℂ) (ha : LSeriesSummable a 2) :
    ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a (n+1) *
      (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ)) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hhalf : 0 < t/2 := by linarith
  have hc : ContinuousOn (fun w : ℝ ↦ ∑' n : ℕ, a (n+1) *
      (Real.exp (-((n+1 : ℕ) : ℝ) * w) : ℂ)) (Ici (t/2)) := by
    apply continuousOn_tsum (fun n ↦ by fun_prop) (heat_weight_summable a ha (t/2) hhalf)
    intro n x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (by positivity))
  exact (hc.continuousAt (Ici_mem_nhds (by linarith))).continuousWithinAt

lemma heat_atTop (a : ℕ → ℂ) (ha : LSeriesSummable a 2) :
    (fun t : ℝ ↦ ∑' n : ℕ, a (n+1) * (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ))
      =O[atTop] (fun t : ℝ ↦ Real.exp (-t)) := by
  let w (n : ℕ) := ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * 1)
  have hw : Summable w := heat_weight_summable a ha 1 zero_lt_one
  apply IsBigO.of_bound ((∑' n, w n) * Real.exp 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have htpos : 0 < t := by linarith
  let v (n : ℕ) := ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * t)
  have hv : Summable v := heat_weight_summable a ha t htpos
  have hnorm (n : ℕ) : ‖a (n+1) * (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ)‖ = v n := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hs := norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ a (n+1) * (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ))
    (by simpa only [hnorm] using hv)
  simp only [hnorm] at hs
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine hs.trans ?_
  calc
    ∑' n, v n ≤ ∑' n, w n * (Real.exp 1 * Real.exp (-t)) := by
      apply hv.tsum_le_tsum _ (hw.mul_right _)
      intro n
      dsimp only [v,w]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr ht)]
    _ = _ := by rw [tsum_mul_right]; ring

lemma heat_locallyIntegrable (a : ℕ → ℂ) (ha : LSeriesSummable a 2) :
    LocallyIntegrableOn (fun t : ℝ ↦ ∑' n : ℕ, a (n+1) *
      (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ)) (Ioi 0) :=
  (heat_continuousOn a ha).locallyIntegrableOn measurableSet_Ioi

lemma heat_rapid_decay (a : ℕ → ℂ) (ha : LSeriesSummable a 2) (r : ℝ) :
    (fun t : ℝ ↦ ∑' n : ℕ, a (n+1) *
      (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ)) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  exact (heat_atTop a ha).trans (by simpa only [neg_one_mul] using
    (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one r).isBigO)

lemma heat_mellin_eq_gamma_mul (a : ℕ → ℂ) (s : ℂ) (hs : 0 < s.re)
    (ha : LSeriesSummable a s) (ha₂ : LSeriesSummable a 2) :
    mellin (fun t : ℝ ↦ ∑' n : ℕ, a (n + 1) * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℂ)) s =
      Complex.Gamma s * LSeries a s := by
  have hTerm : Summable (fun n : ℕ ↦ LSeries.term a s (n + 1)) :=
    (summable_nat_add_iff 1).2 ha
  have hNorm : Summable (fun n : ℕ ↦ ‖a (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ s.re) := by
    simpa only [LSeries.norm_term_eq, Nat.succ_ne_zero, if_false] using hTerm.norm
  have hHeat (t : ℝ) (ht : 0 < t) :
      Summable (fun n : ℕ ↦ a (n + 1) * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℂ)) := by
    apply Summable.of_norm
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using
      heat_weight_summable a ha₂ t ht
  have hM := hasSum_mellin (a := fun n : ℕ ↦ a (n + 1)) (p := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
    (fun _ ↦ Or.inr (by positivity)) hs (fun t ht ↦ (hHeat t ht).hasSum) hNorm
  rw [LSeries, tsum_eq_zero_add' hTerm, LSeries.term_zero, zero_add, ← tsum_mul_left, ← hM.tsum_eq]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), mul_div_assoc]
  norm_cast

lemma exists_continuation_of_mellin_decay (F : ℝ → ℂ) (a : ℕ → ℂ)
    (hInt : LocallyIntegrableOn F (Ioi 0))
    (hTop : ∀ u : ℝ, F =O[atTop] fun t : ℝ ↦ t ^ u)
    (hZero : ∀ u : ℝ, F =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ u)
    (hMellin : ∀ s : ℂ, 3 / 2 < s.re → mellin F s = Complex.Gamma s * LSeries a s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s := by
  have hDiff : Differentiable ℂ (mellin F) := by
    intro s
    exact (mellin_hasDerivAt_of_isBigO_rpow
      (a := s.re + 1) (b := s.re - 1) hInt (hTop _) (by linarith)
      (hZero _) (by linarith)).2.differentiableAt
  refine ⟨fun s ↦ mellin F s * (Complex.Gamma s)⁻¹, ?_, ?_⟩
  · intro s
    exact ((hDiff.analyticAt s).mul (Complex.differentiable_one_div_Gamma.analyticAt s)).meromorphicAt
  · intro s hs
    have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    change mellin F s * (Complex.Gamma s)⁻¹ = LSeries a s
    rw [hMellin s hs]
    field_simp

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro hSeries hZero K hK hNF hEq E hE
  let a := fun n : ℕ ↦ (E.LFunction n : ℂ)
  let F := fun t : ℝ ↦ ∑' n : ℕ, a (n + 1) * (Real.exp (-((n + 1 : ℕ) : ℝ) * t) : ℂ)
  have h₂ : LSeriesSummable a 2 := hSeries K E 2 (by norm_num)
  apply exists_continuation_of_mellin_decay F a
  · exact (heat_continuousOn a h₂).locallyIntegrableOn measurableSet_Ioi
  · intro u
    apply (heat_atTop a h₂).trans
    simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one u).isBigO
  · exact hZero K E
  · intro s hs
    exact heat_mellin_eq_gamma_mul a s (by linarith) (hSeries K E s hs) h₂

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1
