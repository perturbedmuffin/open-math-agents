import OMAReductions.R_mse_3531282_R1
import Mathlib

/-! Panov's polar map for `σ₁ < 1 / 2` (MathOverflow 352982, answer 353075).

With `k = σ₂ / σ₁` and `c = 1 / σ₁ - 1 > 1`, the map `G z = σ₁ exp (A (log (z + c)))`, where
`A w = re w + i k im w`, is `r e^{iθ} ↦ σ₁ r e^{i k θ}` in polar coordinates around `-c`. On the closed unit
disk, `|G z| = σ₁ |z + c| ≤ σ₁ (1 + c) = 1`. Its differential is `h ↦ σ₁ E A (h / (z + c))` with
`|E| = |z + c|`, so it has determinant `σ₁² k = 1` and squared Frobenius norm `σ₁² (1 + k²) = σ₁² + σ₂²`. -/

namespace OMA.Mse3531282H1

open Complex

/-- The real-linear map `w ↦ re w + i k im w`. -/
noncomputable def stretch (k : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + Complex.imCLM.smulRight ((k : ℂ) * Complex.I)

lemma stretch_re (k : ℝ) (w : ℂ) : (stretch k w).re = w.re := by
  simp [stretch]

lemma stretch_im (k : ℝ) (w : ℂ) : (stretch k w).im = k * w.im := by
  simp [stretch]
  ring

lemma hasFDerivAt_G (s k c : ℝ) (z : ℂ) (hz : z + c ∈ slitPlane) :
    HasFDerivAt (fun t : ℂ => (s : ℂ) * Complex.exp (stretch k (Complex.log (t + c))))
      ((s : ℂ) • (Complex.exp (stretch k (Complex.log (z + c))) •
        (stretch k).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 / (z + c))).restrictScalars ℝ))) z := by
  have h1 : HasDerivAt (fun t : ℂ => Complex.log (t + c)) (1 / (z + c)) z :=
    ((hasDerivAt_id' z).add_const (c : ℂ)).clog hz
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  have h3 := (stretch k).hasFDerivAt.comp z h2
  have h4 := h3.cexp
  exact h4.const_mul (s : ℂ)

lemma key_norm (k c : ℝ) (z : ℂ) (hz : z + c ∈ slitPlane) :
    ((Complex.exp (stretch k (Complex.log (z + c)))).re * (Complex.exp (stretch k (Complex.log (z + c)))).re +
      (Complex.exp (stretch k (Complex.log (z + c)))).im * (Complex.exp (stretch k (Complex.log (z + c)))).im) *
      ((1 / (z + c)).re * (1 / (z + c)).re + (1 / (z + c)).im * (1 / (z + c)).im) = 1 := by
  have hp : z + c ≠ 0 := slitPlane_ne_zero hz
  have hE : ‖Complex.exp (stretch k (Complex.log (z + c)))‖ = ‖z + c‖ := by
    rw [Complex.norm_exp, stretch_re, Complex.log_re]
    exact Real.exp_log (norm_pos_iff.mpr hp)
  have hq : ‖1 / (z + c)‖ = ‖z + c‖⁻¹ := by simp
  rw [← Complex.normSq_apply, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hE, hq]
  have : ‖z + c‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  field_simp

lemma main_H1 : OMA.R_mse_3531282_R1.H1 := by
  unfold OMA.R_mse_3531282_R1.H1
  intro σ₁ σ₂ h0 h12 hp hhalf
  set k : ℝ := σ₂ / σ₁ with hk
  set c : ℝ := 1 / σ₁ - 1 with hc
  have hc1 : 1 < c := by
    rw [hc, lt_sub_iff_add_lt, lt_div_iff₀ h0]
    linarith
  have hsk : σ₁ * σ₁ * k = 1 := by
    rw [hk]
    field_simp
    linarith
  have hsk2 : σ₁ * k = σ₂ := by
    rw [hk]
    field_simp
  have hsc : σ₁ * (1 + c) = 1 := by
    rw [hc]
    field_simp
    ring
  set e := Complex.orthonormalBasisOneI.repr with he
  set G : ℂ → ℂ := fun t => (σ₁ : ℂ) * Complex.exp (stretch k (Complex.log (t + c))) with hG
  have hU : ∀ v : OMA.S_mse_3531282.R2, v ∈ OMA.S_mse_3531282.closedDisk → -c < (e.symm v).re := by
    intro v hv
    have hv' : ‖v‖ ≤ 1 := by simpa [OMA.S_mse_3531282.closedDisk] using hv
    have h1 : |(e.symm v).re| ≤ ‖e.symm v‖ := Complex.abs_re_le_norm _
    have h2 : ‖e.symm v‖ = ‖v‖ := e.symm.norm_map v
    have h3 := neg_abs_le (e.symm v).re
    linarith
  have hslit : ∀ v : OMA.S_mse_3531282.R2, -c < (e.symm v).re → e.symm v + c ∈ slitPlane := by
    intro v hv
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  refine ⟨{v | -c < (e.symm v).re}, fun v => e (G (e.symm v)), ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp e.symm.continuous)
  · intro v hv
    exact hU v hv
  · intro v hv
    apply ContDiffAt.contDiffWithinAt
    have hz := hslit v hv
    have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℂ => Complex.log (t + c)) (e.symm v) :=
      ((Complex.contDiffAt_log hz).comp (e.symm v) (contDiffAt_id.add contDiffAt_const)).restrict_scalars ℝ
    have hGd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (e.symm v) :=
      contDiffAt_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp _
        ((stretch k).contDiff.contDiffAt.comp _ hlog))
    exact e.contDiff.contDiffAt.comp v (hGd.comp v e.symm.contDiff.contDiffAt)
  · intro v hv
    have hz := hslit v (hU v hv)
    have hv' : ‖v‖ ≤ 1 := by simpa [OMA.S_mse_3531282.closedDisk] using hv
    have hp0 : e.symm v + c ≠ 0 := slitPlane_ne_zero hz
    have hn : ‖G (e.symm v)‖ = σ₁ * ‖e.symm v + c‖ := by
      simp only [hG, norm_mul, Complex.norm_real, Complex.norm_exp, stretch_re, Complex.log_re,
        Real.norm_eq_abs, abs_of_pos h0]
      rw [Real.exp_log (norm_pos_iff.mpr hp0)]
    have h3 : ‖e.symm v + c‖ ≤ ‖e.symm v‖ + c := by
      have := norm_add_le (e.symm v) (c : ℂ)
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < c)] at this
    have h4 : ‖e.symm v‖ = ‖v‖ := e.symm.norm_map v
    show e (G (e.symm v)) ∈ OMA.S_mse_3531282.closedDisk
    rw [OMA.S_mse_3531282.closedDisk, Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map, hn]
    calc σ₁ * ‖e.symm v + c‖ ≤ σ₁ * (1 + c) := by
          apply mul_le_mul_of_nonneg_left _ h0.le
          linarith
      _ = 1 := hsc
  · intro x hx
    have hz := hslit x (hU x hx)
    have hGd := hasFDerivAt_G σ₁ k c (e.symm x) hz
    have hf : HasFDerivAt (fun v => e (G (e.symm v)))
        ((e.toContinuousLinearEquiv : ℂ →L[ℝ] OMA.S_mse_3531282.R2).comp
          (((σ₁ : ℂ) • (Complex.exp (stretch k (Complex.log (e.symm x + c))) •
            (stretch k).comp
              ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 / (e.symm x + c))).restrictScalars ℝ))).comp
            (e.symm.toContinuousLinearEquiv : OMA.S_mse_3531282.R2 →L[ℝ] ℂ))) x :=
      (e.toContinuousLinearEquiv.hasFDerivAt).comp x (hGd.comp x e.symm.toContinuousLinearEquiv.hasFDerivAt)
    have key := key_norm k c (e.symm x) hz
    have he0 : ∀ w : ℂ, (e w) 0 = w.re := fun w => by simp [he]
    have he1 : ∀ w : ℂ, (e w) 1 = w.im := fun w => by simp [he]
    have hs0 : e.symm (EuclideanSpace.single 0 1) = 1 := by simp [he]
    have hs1 : e.symm (EuclideanSpace.single 1 1) = Complex.I := by simp [he]
    simp only [OMA.S_mse_3531282.matrixOfCLM, hf.fderiv, Matrix.det_fin_two, Fin.sum_univ_two]
    simp
    simp only [he0, he1, hs0, hs1]
    simp only [one_div] at key
    set E := cexp ((stretch k) (log (e.symm x + ↑c))) with hE
    set q := (e.symm x + (c : ℂ))⁻¹ with hq
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, stretch_re, stretch_im,
      one_mul, Complex.I_re, Complex.I_im, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
    constructor
    · linear_combination (σ₁ * σ₁ * k) * key + hsk
    · linear_combination (σ₁ ^ 2 * (1 + k ^ 2)) * key + (σ₁ * k + σ₂) * hsk2

end OMA.Mse3531282H1

theorem OMA.solution : OMA.R_mse_3531282_R1.H1 := OMA.Mse3531282H1.main_H1
