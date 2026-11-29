import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import Mathlib

/-! Truncate the Fourier expansion of the real Mellin kernel in the elliptic coefficients.
H1 identifies its Fourier expansion, H2 bounds the coefficients, and H3 asks for a finite
sum separated from zero by an explicit error margin. The test weights depend only on the
level and the derivative index. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R2

open Set MeasureTheory

private theorem integrable_polynomial_envelope {c : ℝ} (hc : 0 < c) (j : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ j * Real.exp (-(c / 2) * t)) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j : ℝ)) (b := c / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) zero_lt_one (half_pos hc)
  simpa only [Real.rpow_natCast, Real.rpow_one] using h.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))

private theorem log_kernel_le_envelope {c : ℝ} (hc : 0 < c) (j n : ℕ) {t : ℝ} (ht : 1 < t) :
    Real.log t ^ j * Real.exp (-c * (n + 1) * t) ≤
      Real.exp (-(c / 2) * (n + 1)) * (t ^ j * Real.exp (-(c / 2) * t)) := by
  have hlog := Real.log_nonneg ht.le
  have hp : Real.log t ^ j ≤ t ^ j := pow_le_pow_left₀ hlog (Real.log_le_self (by linarith)) j
  have ht' : 0 ≤ t-1 := by linarith
  have hdec : -(c * ((n : ℝ) + 1)) * t ≤ -(c / 2) * (n + 1) + -(c / 2) * t := by
    nlinarith [mul_nonneg hc.le ht', mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg n)) ht',
      mul_nonneg hc.le (Nat.cast_nonneg n)]
  rw [show Real.exp (-(c / 2) * (n + 1)) * (t ^ j * Real.exp (-(c / 2) * t)) =
    t ^ j * Real.exp (-(c / 2) * (n + 1) + -(c / 2) * t) by rw [Real.exp_add]; ring]
  exact mul_le_mul hp (Real.exp_le_exp.mpr (by simpa only [neg_mul] using hdec)) (Real.exp_pos _).le
    (pow_nonneg (by linarith) _)

private theorem integral_log_kernel_bound {c : ℝ} (hc : 0 < c) (j n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.log t ^ j * Real.exp (-c * (n + 1) * t)) (Ioi 1) ∧
    |∫ t in Ioi (1 : ℝ), Real.log t ^ j * Real.exp (-c * (n + 1) * t)| ≤
      Real.exp (-(c / 2) * (n + 1)) * ∫ t in Ioi (1 : ℝ), t ^ j * Real.exp (-(c / 2) * t) := by
  have hi := (integrable_polynomial_envelope hc j).const_mul (Real.exp (-(c / 2) * (n + 1)))
  have hn {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ Real.log t ^ j * Real.exp (-c * (n+1) * t) :=
    mul_nonneg (pow_nonneg (Real.log_nonneg ht.le) _) (Real.exp_pos _).le
  have hker : IntegrableOn (fun t : ℝ ↦ Real.log t ^ j * Real.exp (-c * (n + 1) * t)) (Ioi 1) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (s := Ioi (1 : ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ht)]
    exact log_kernel_le_envelope hc j n ht
  refine ⟨hker, ?_⟩
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun t ht ↦ hn ht)), ← integral_const_mul]
  exact setIntegral_mono_on hker hi measurableSet_Ioi fun t ht ↦ log_kernel_le_envelope hc j n ht

private theorem hasse_moment_abs_le_geometric {c C a I : ℝ} (n : ℕ)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : |a| ≤ 2 * ((n : ℝ) + 1))
    (hI : |I| ≤ Real.exp (-(c/2) * ((n : ℝ) + 1)) * C) :
    |a * I| ≤ (8 / c * C) * (Real.exp (-(c/4))) ^ n := by
  let x := (c/4) * ((n : ℝ) + 1)
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hcoef : 2 * ((n : ℝ) + 1) ≤ (8/c) * Real.exp x := by
    calc
      2 * ((n : ℝ) + 1) = (8 / c) * x := by dsimp [x]; field_simp; ring
      _ ≤ (8 / c) * Real.exp x := mul_le_mul_of_nonneg_left hxe (by positivity)
  have he : x + -(c/2) * ((n : ℝ) + 1) ≤ (n : ℝ) * (-(c/4)) := by
    dsimp [x]
    linarith
  calc
    |a * I| = |a| * |I| := abs_mul _ _
    _ ≤ ((8/c) * Real.exp x) * (Real.exp (-(c/2) * ((n : ℝ) + 1)) * C) :=
      mul_le_mul (ha.trans hcoef) hI (abs_nonneg _) (by positivity)
    _ = (8/c * C) * Real.exp (x + -(c/2) * ((n : ℝ) + 1)) := by
      rw [Real.exp_add]; ring
    _ ≤ (8/c * C) * Real.exp ((n : ℝ) * (-(c/4))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ = (8 / c * C) * (Real.exp (-(c/4))) ^ n := by rw [Real.exp_nat_mul]

private theorem abs_sub_partialSum_le_geometric {b : ℕ → ℝ} {S D q : ℝ}
    (hs : HasSum b S) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hb : ∀ n : ℕ, |b n| ≤ D * q ^ n) (B : ℕ) :
    |S - ∑ k ∈ Finset.range B, b k| ≤ D * q ^ B / (1 - q) := by
  have ht := (hasSum_nat_add_iff' B).2 hs
  have hg : HasSum (fun n : ℕ ↦ D * q ^ (n+B)) (D * q ^ B / (1-q)) := by
    simpa only [pow_add, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using
      (hasSum_geometric_of_lt_one hq hq₁).mul_left (D * q ^ B)
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    exact hasSum_le (fun n ↦ (neg_le_abs _).trans (hb (n+B))) ht.neg hg
  · exact hasSum_le (fun n ↦ (le_abs_self _).trans (hb (n+B))) ht hg

private theorem hasSum_integral_fourier_moment {c : ℝ} (hc : 0 < c) (j : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, |a n| ≤ 2 * ((n : ℝ) + 1)) (F : ℝ → ℝ)
    (hF : ∀ t : ℝ, 1 < t → HasSum (fun n : ℕ ↦ a n * Real.exp (-c * (n + 1) * t)) (F t)) :
    HasSum (fun n : ℕ ↦ a n * ∫ t in Ioi (1 : ℝ), Real.log t ^ j * Real.exp (-c * (n + 1) * t))
      (∫ t in Ioi (1 : ℝ), Real.log t ^ j * F t) := by
  let K (n : ℕ) (t : ℝ) := Real.log t ^ j * Real.exp (-c * (n + 1) * t)
  let C := ∫ t in Ioi (1 : ℝ), t ^ j * Real.exp (-(c / 2) * t)
  have hC : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (pow_nonneg (by simpa only [mem_Ioi] using (lt_trans zero_lt_one ht).le) _) (Real.exp_pos _).le
  have hK (n : ℕ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ K n t :=
    mul_nonneg (pow_nonneg (Real.log_nonneg ht.le) _) (Real.exp_pos _).le
  have hint (n : ℕ) : IntegrableOn (fun t ↦ a n * K n t) (Ioi (1:ℝ)) :=
    (integral_log_kernel_bound hc j n).1.const_mul _
  have hnorm (n : ℕ) : (∫ t in Ioi (1 : ℝ), ‖a n * K n t‖) = |a n * ∫ t in Ioi (1 : ℝ), K n t| := by
    rw [abs_mul, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ hK n ht)), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change ‖a n * K n t‖ = |a n| * K n t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK n ht)]
  have hq : Real.exp (-(c/4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (8/c*C)
  have hsum : Summable (fun n : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖a n * K n t‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) (fun n ↦ ?_) hgeom
    rw [hnorm]
    exact hasse_moment_abs_le_geometric n hc hC (ha n) (integral_log_kernel_bound hc j n).2
  have hh := hasSum_integral_of_summable_integral_norm hint hsum
  have heq : (∫ t in Ioi (1 : ℝ), ∑' n, a n * K n t) = ∫ t in Ioi (1 : ℝ), Real.log t ^ j * F t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hp := ((hF t ht).mul_left (Real.log t ^ j)).tsum_eq
    simpa only [K, mul_left_comm (Real.log t ^ j) (a _)] using hp
  rw [← heq]
  simpa only [K, integral_const_mul] using hh

/-- Fourier expansion on the tail of the normalized weight-two Mellin kernel. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ), 0 < N →
    HasseWeil.HasAnalyticContinuation E L → IsStrongFEPair P →
    P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    ∀ t : ℝ, 1 < t → HasSum (fun n : ℕ ↦ (E.LFunction (n+1) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt N) * ((n : ℝ) + 1) * t)) (P.f t).re

/-- A coarse coefficient bound, implied by the Hasse bound and multiplicativity. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    |(E.LFunction (n+1) : ℝ)| ≤ 2 * ((n : ℝ) + 1)

/-- A finite certificate involving only elliptic Dirichlet coefficients and universal
real weights. The functional equation specifies the level normalization. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) (L : ℂ → ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    let Λ := (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L
    (∀ s : ℂ, Λ (2-s) = (-1 : ℂ) ^ Module.finrank ℤ E.Point * Λ s) →
    let c : ℝ := 2 * Real.pi / Real.sqrt N
    let q := Real.exp (-(c/4))
    ∃ j B : ℕ, j ≤ Module.finrank ℤ E.Point + 1 ∧
      (-1 : ℂ) ^ j = (-1 : ℂ) ^ Module.finrank ℤ E.Point ∧
      (8 / c * (∫ t in Ioi (1 : ℝ), t ^ j * Real.exp (-(c/2) * t))) *
        q ^ B / (1-q) <
      |∑ n ∈ Finset.range B, (E.LFunction (n+1) : ℝ) *
        ∫ t in Ioi (1 : ℝ), Real.log t ^ j * Real.exp (-c * ((n : ℝ) + 1) * t)|


theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H4 := by
  intro hFourier hHasse hCert E _ N L P hN hL hP hk hSelf hComplete _ hε
  let c : ℝ := 2 * Real.pi / Real.sqrt N
  have hc : 0 < c := by dsimp [c]; positivity
  let q := Real.exp (-(c/4))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hreflect (s : ℂ) : P.Λ (2-s) = (-1 : ℂ) ^ Module.finrank ℤ E.Point * P.Λ s := by
    have hs := P.functional_equation s
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq, hε] at hs
    simpa only [Complex.ofReal_ofNat, smul_eq_mul] using hs
  obtain ⟨j, B, hj, hpar, hgap⟩ := hCert E N L hN hL (by simpa only [← hComplete] using hreflect)
  let C := ∫ t in Ioi (1 : ℝ), t ^ j * Real.exp (-(c/2) * t)
  have hC : 0 ≤ C := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    apply mul_nonneg (pow_nonneg (le_trans zero_le_one ht.le) _) (Real.exp_pos _).le
  let b (n : ℕ) := (E.LFunction (n+1) : ℝ) *
    ∫ t in Ioi (1 : ℝ), Real.log t ^ j * Real.exp (-c * ((n : ℝ) + 1) * t)
  have hb (n : ℕ) : |b n| ≤ (8 / c * C) * q ^ n :=
    hasse_moment_abs_le_geometric n hc hC (hHasse E n)
      (integral_log_kernel_bound hc j n).2
  have hsum : HasSum b (∫ t in Ioi (1 : ℝ), Real.log t ^ j * (P.f t).re) := by
    exact hasSum_integral_fourier_moment hc j _ (hHasse E) _ (hFourier E N L P hN hL hP hk hSelf hComplete)
  have hnonzero : (∫ t in Ioi (1 : ℝ), Real.log t ^ j * (P.f t).re) ≠ 0 := by
    intro hz
    have hbound := abs_sub_partialSum_le_geometric hsum hq hq1 hb B
    rw [hz, zero_sub, abs_neg] at hbound
    exact (not_lt_of_ge hbound) hgap
  refine ⟨1, fun _ ↦ j, fun _ ↦ 1, fun _ ↦ hj, fun _ ↦ hpar, ?_⟩
  simpa using hnonzero

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R2
