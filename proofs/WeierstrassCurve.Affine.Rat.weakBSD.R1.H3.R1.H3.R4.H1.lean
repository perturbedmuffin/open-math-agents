import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

/-! A nonzero first Fourier coefficient forces finite Taylor order of the Hecke L-function. -/

namespace BSDTaylorOrder

-- Euler-factor multiplicativity argument from reduction PR 116964.
lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hconst
  · have hinf : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hzero]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The formal L-function of any Weierstrass curve over a number field is multiplicative,
and in particular has leading coefficient `W.LFunction 1 = 1`. -/
lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))
  exact hmul.1

open Filter in
theorem cuspL_nonzero_of_first (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (h₁ : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f ≠ 0 := by
  let c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hs (s : ℂ) (hs : 2 < s.re) :
      HasSum (LSeries.term c s) (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    convert h using 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  intro hzero
  have hs3 : LSeriesSummable c (3 : ℂ) := (hs 3 (by norm_num)).summable
  have hlt : LSeries.abscissaOfAbsConv c < ⊤ :=
    lt_of_le_of_lt hs3.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    change LSeries c x = 0
    rw [show LSeries c x = ModularForm.L (two_pos : (0 : ℤ) < 2) f x from
      (hs x (by simpa using hx)).tsum_eq, hzero]
    rfl
  exact h₁ (((LSeries_eventually_eq_zero_iff'.mp hev).resolve_right hlt.ne) 1 one_ne_zero)

private theorem first_nonzero_derivative {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j f 1 = 0) ∧ iteratedDeriv a f 1 ≠ 0 := by
  have hfin : analyticOrderAt f 1 ≠ ⊤ :=
    fun h ↦ hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hf.analyticAt).mp h)
  exact ⟨analyticOrderNatAt f 1,
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.analyticAt 1)).mp
      (Nat.cast_analyticOrderNatAt hfin).symm⟩

end BSDTaylorOrder

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E _ N _ f hc
  apply BSDTaylorOrder.first_nonzero_derivative (CuspForm.differentiable_L _ f)
  apply BSDTaylorOrder.cuspL_nonzero_of_first N f
  rw [hc 1 (by decide), BSDTaylorOrder.LFunction_apply_one]
  norm_num
