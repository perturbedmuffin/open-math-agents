import OMAStatements.S_mo_156813

-- Reduction mo-156813.R1 of Erdös-Fuchs Theorem for multivariate linear forms
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open Filter Asymptotics MeasureTheory
open scoped Interval Topology

namespace OMA.R_mo_156813_R1

-- Identify the cumulative error series by multiplying the two dilated indicator series.
def H1 : Prop :=
  ∀ (A : Set ℕ) (c : ℝ) (z : ℂ), ‖z‖ < 1 →
    (∑' n : ℕ, ((∑ m ∈ Finset.range (n + 1),
      ((OMA.S_mo_156813.r23 A m : ℝ) - c) : ℝ) : ℂ) * z ^ n) =
      ((∑' a : ℕ, A.indicator (fun a ↦ z ^ (2 * a)) a) *
       (∑' b : ℕ, A.indicator (fun b ↦ z ^ (3 * b)) b) - (c : ℂ) / (1 - z)) / (1 - z)

-- Parseval and exponential weighting transfer a pointwise error bound to the circle mean square.
def H2 : Prop :=
  ∀ (u : ℕ → ℝ), u =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) / √(Real.log n)) →
    (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
      let z := Complex.exp ((↑(-(1 : ℝ) / (N : ℝ)) : ℂ) + (t : ℂ) * Complex.I)
      ‖∑' n : ℕ, (u n : ℂ) * z ^ n‖ ^ 2) =o[atTop]
        (fun N : ℕ ↦ (N : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)) ^ 2)

-- A lower bound on the circle mean square isolates the estimate for distinct dilations.
def H3 : Prop :=
  ∀ (A : Set ℕ) (c : ℝ), A ⊆ Set.Ioi 0 → A.Infinite → 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
      δ * ((N : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)) ^ 2) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          let z := Complex.exp ((↑(-(1 : ℝ) / (N : ℝ)) : ℂ) + (t : ℂ) * Complex.I)
          ‖((∑' a : ℕ, A.indicator (fun a ↦ z ^ (2 * a)) a) *
            (∑' b : ℕ, A.indicator (fun b ↦ z ^ (3 * b)) b) - (c : ℂ) / (1 - z)) / (1 - z)‖ ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_156813.main := by
  intro hSeries hUpper hLower
  rintro ⟨A, c, hA, hInf, hc, hError⟩
  obtain ⟨δ, hδ, hFreq⟩ := hLower A c hA hInf hc
  have hBound := (hUpper _ hError).bound (show 0 < δ / 2 by positivity)
  have hLarge : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  obtain ⟨N, ⟨hN, hBoundN⟩, hLowerN⟩ := ((hLarge.and hBound).and_frequently hFreq).exists
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hScale : 0 < (N : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)) ^ 2 :=
    mul_pos (by linarith) (pow_pos (div_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.sqrt_pos.2 (Real.log_pos hNreal))) _)
  have hRadius (t : ℝ) :
      ‖Complex.exp ((↑(-(1 : ℝ) / (N : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ < 1 := by
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  simp only [hSeries A c _ (hRadius _)] at hBoundN
  rw [Real.norm_of_nonneg hScale.le] at hBoundN
  have hTooSmall := (hLowerN.trans (le_abs_self _)).trans hBoundN
  nlinarith [mul_pos hδ hScale]

end OMA.R_mo_156813_R1
