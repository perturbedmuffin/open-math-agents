import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
import Mathlib

/-!
For analytic order zero or one the rank theorem and finiteness of Sha give
an exact point-quotient count and a constant tail of Sha layers. For higher
order it suffices to identify the stabilized Sha multiplier. The parent
reduction proves stabilization from finiteness at the first Sha layer and
converts an exact rate into the required cofinal comparison.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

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




/-- The arithmetic consequence of the analytic rank zero and one theorems. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ a : ℕ, a ≤ 1 →
      (∀ j < a, iteratedDeriv j L 1 = 0) → iteratedDeriv a L 1 ≠ 0 →
      0 < T ∧ D = 2 ^ a * T ∧ ∃ m, 0 < s m ∧ ∀ n ≥ m, s n = s m

/-- The stabilized multiplier for analytic order at least two. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ j : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ j)).range
    ∀ a : ℕ, 2 ≤ a →
      (∀ j < a, iteratedDeriv j L 1 = 0) → iteratedDeriv a L 1 ≠ 0 →
      0 < T ∧ Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
      D * Nat.card V = 2 ^ a * T

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro low high E hE N hN f hc
  let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
  let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  let s := fun n : ℕ ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
    ⨅ j : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ j)).range
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have hnonzero : L ≠ 0 := by
    apply cuspL_nonzero_of_first N f
    rw [hc 1 (by decide), LFunction_apply_one]
    norm_num
  obtain ⟨a, hvan, hne⟩ := first_nonzero_derivative hdiff hnonzero
  refine ⟨a, hvan, hne, ?_⟩
  change ∃ C : ℕ, ∀ K : ℕ, ∃ n ≥ K,
    D ^ n * s n ≤ C * (2 ^ a * T) ^ n ∧ (2 ^ a * T) ^ n ≤ C * (D ^ n * s n)
  by_cases hlow : a ≤ 1
  · obtain ⟨hT, hrate, m, hsm, hstable⟩ := low E N f hc a hlow hvan hne
    have hB : 0 < 2 ^ a * T := Nat.mul_pos (by positivity) hT
    change D = 2 ^ a * T at hrate
    change ∀ n ≥ m, s n = s m at hstable
    have hD : 0 < D := by simpa only [hrate] using hB
    have htail : ∀ n ≥ m, 0 < s n ∧ s (n + 1) = 1 * s n := by
      intro n hn
      rw [hstable (n + 1) (by omega), hstable n hn, one_mul]
      exact ⟨hsm, rfl⟩
    exact window_of_rate hD hB htail (by simpa only [Nat.mul_one] using hrate)
  · have ha : 2 ≤ a := by omega
    obtain ⟨hT, hfin, hrate⟩ := high E N f hc a ha hvan hne
    obtain ⟨hpos, m, hstable⟩ := torsion_growth E.tateShafarevich 2 hfin
    have hB : 0 < 2 ^ a * T := Nat.mul_pos (by positivity) hT
    change D * Nat.card V = 2 ^ a * T at hrate
    have hD : 0 < D := Nat.pos_of_ne_zero (fun hzero ↦ by
      rw [hzero, zero_mul] at hrate
      exact hB.ne' hrate.symm)
    exact window_of_rate hD hB (fun n hn ↦ ⟨hpos n, hstable n hn⟩) hrate

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3
