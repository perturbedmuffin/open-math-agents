import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

/-!
# Central derivatives from the half-Mellin integral

With a positive level N the Fourier expansion at height t / √N is denoted by θ.
Splitting its Mellin transform at t = 1 and using the reciprocal transformation
gives a factor of 1 + ε(-1)^k in the kth central derivative. Thus only the
half-line logarithmic moments of the matching parity enter the rank comparison.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2

open Filter MeasureTheory
open scoped Topology

private theorem order_from_half_mellin_moments {L F U : ℂ → ℂ} {M : ℕ → ℂ} {ε : ℂ} {d : ℕ}
    (hF : AnalyticAt ℂ F 1) (hU : AnalyticAt ℂ U 1) (hU0 : U 1 ≠ 0)
    (hcomp : F =ᶠ[𝓝[≠] (1 : ℂ)] U * L)
    (hT : ∀ k ≤ d, iteratedDeriv k F 1 = (1 + ε * (-1 : ℂ)^k) * M k)
    (hε : ε = (-1 : ℂ)^d)
    (hzero : ∀ k < d, k % 2 = d % 2 → M k = 0)
    (hfirst : M d ≠ 0) : meromorphicOrderAt L 1 = (d : WithTop ℤ) := by
  have horder : analyticOrderAt F 1 = d := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mpr
    constructor
    · intro k hk
      rw [hT k hk.le, hε]
      by_cases h : k % 2 = d % 2
      · simp [hzero k hk h]
      · rw [neg_one_pow_eq_pow_mod_two d, neg_one_pow_eq_pow_mod_two k]
        rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
          rcases Nat.mod_two_eq_zero_or_one k with hk' | hk' <;>
          simp_all
    · rw [hT d le_rfl, hε, ← mul_pow]
      norm_num [hfirst]
  rw [← meromorphicOrderAt_mul_of_ne_zero (f := L) hU hU0,
    ← meromorphicOrderAt_congr hcomp, hF.meromorphicOrderAt_eq, horder]
  simp

private theorem central_deriv_of_reflected_half {F A : ℂ → ℂ} {ε : ℂ}
    (hA : AnalyticAt ℂ A 1)
    (hF : F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ A z + ε * A (2 - z)) (k : ℕ) :
    iteratedDeriv k F 1 = (1 + ε * (-1 : ℂ) ^ k) * iteratedDeriv k A 1 := by
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ A (2 - z)) 1 := by
    have hcenter : (2 : ℂ) - 1 = 1 := by norm_num
    have ha : AnalyticAt ℂ A (2 - (1 : ℂ)) := hcenter.symm ▸ hA
    exact ha.comp (by fun_prop)
  have hB : AnalyticAt ℂ (fun z : ℂ ↦ ε * A (2 - z)) 1 := analyticAt_const.mul hc
  rw [hF.iteratedDeriv_eq k, iteratedDeriv_fun_add hA.contDiffAt
    hB.contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul]
  norm_num
  ring

private theorem mellin_unit (b : ℝ) :
    AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (s * (Real.log b : ℂ)) * Complex.Gamma s) 1 ∧
      Complex.exp (1 * (Real.log b : ℂ)) * Complex.Gamma 1 ≠ 0 := by
  have hΓ : AnalyticAt ℂ Complex.Gamma 1 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hpos : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    filter_upwards [hpos] with s hs
    apply Complex.differentiableAt_Gamma
    intro k h
    rw [h] at hs
    simp at hs
    exact (not_lt.mpr (Nat.cast_nonneg k)) hs
  constructor
  · exact (show AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (s * (Real.log b : ℂ))) 1 by fun_prop).mul hΓ
  · simp [Complex.Gamma_one, Complex.exp_ne_zero]

/-- Fricke reciprocity with the sign predicted by the 2-primary Selmer parity. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let d := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  ∃ N : ℕ, 0 < N ∧
    let θ : ℝ → ℂ := fun t ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * t / Real.sqrt N)) : ℂ)
    ∀ t : ℝ, 0 < t → θ t⁻¹ = (-1 : ℂ)^d * (t : ℂ)^2 * θ t

/-- The analytic Mellin calculation for any positive level satisfying reciprocity.
The completion factor is (√N / (2π))^s Γ(s). -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∀ (N : ℕ) (b : ℕ), 0 < N →
  let θ : ℝ → ℂ := fun t ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * t / Real.sqrt N)) : ℂ)
  (∀ t : ℝ, 0 < t → θ t⁻¹ = (-1 : ℂ)^b * (t : ℂ)^2 * θ t) →
  ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
    let a : ℝ := Real.sqrt N / (2 * Real.pi)
    let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (Real.log a : ℂ)) * Complex.Gamma s * L s
    let A : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (1 : ℝ),
      θ t * Complex.exp ((s - 1) * (Real.log t : ℂ))
    AnalyticAt ℂ A 1 ∧
      (F =ᶠ[𝓝 (1 : ℂ)] fun s ↦ A s + (-1 : ℂ)^b * A (2 - s)) ∧
      ∀ k : ℕ, iteratedDeriv k A 1 =
        ∫ t in Set.Ioi (1 : ℝ), θ t * (Real.log t : ℂ)^k

/-- Lower logarithmic moments vanish in the parity of the predicted rank. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let d := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  ∀ N : ℕ, 0 < N →
  let θ : ℝ → ℂ := fun t ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * t / Real.sqrt N)) : ℂ)
  (∀ t : ℝ, 0 < t → θ t⁻¹ = (-1 : ℂ)^d * (t : ℂ)^2 * θ t) →
  ∀ k < d, k % 2 = d % 2 →
    (∫ t in Set.Ioi (1 : ℝ), θ t * (Real.log t : ℂ)^k) = 0

/-- The logarithmic moment at the predicted rank is nonzero. -/
def H4 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let d := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  ∀ N : ℕ, 0 < N →
  let θ : ℝ → ℂ := fun t ↦ ∑' n : ℕ, (E.LFunction n : ℂ) *
      (Real.exp (-(2 * Real.pi * (n : ℝ) * t / Real.sqrt N)) : ℂ)
  (∀ t : ℝ, 0 < t → θ t⁻¹ = (-1 : ℂ)^d * (t : ℂ)^2 * θ t) →
  (∫ t in Set.Ioi (1 : ℝ), θ t * (Real.log t : ℂ)^d) ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro hfricke htransform hlower hleading E inst
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let d := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  obtain ⟨N, hN, hrecip⟩ := hfricke E
  obtain ⟨L, hL, hA, hsplit, hmoment⟩ := htransform E N d hN hrecip
  let a : ℝ := Real.sqrt N / (2 * Real.pi)
  let U : ℂ → ℂ := fun s ↦ Complex.exp (s * (Real.log a : ℂ)) * Complex.Gamma s
  obtain ⟨hU, hU0⟩ := mellin_unit a
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  apply order_from_half_mellin_moments (F := U * L) (U := U) (d := d)
    (hU.mul (hL.1 1)) hU hU0 Filter.EventuallyEq.rfl
    (fun k _ ↦ (central_deriv_of_reflected_half hA hsplit k).trans (by rw [hmoment k])) rfl
    (hlower E N hN hrecip) (hleading E N hN hrecip)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2
