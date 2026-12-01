import FormalConjectures.Wikipedia.GapConjecture

-- Reduction GapConjecture.gap_conjecture.R3 of Gap conjecture
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Grigorchuk’s structural reduction to residually finite groups and simple groups,
arXiv:2611.16279, Theorem 3.1 and Corollary 3.2. The growth comparison in H1
comes from a quotient of the original group or a simple quotient of a finitely
generated subgroup. H2 and H3 are the square-root exponential lower bound in
the two resulting classes.
-/

namespace OMA.R_GapConjecture_gap_conjecture_R3

open Filter GromovPolynomialGrowth

/-- Structural reduction of intermediate growth to two classes of groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    ¬ (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ (H : Type) (instH : Group H), letI := instH
      ∃ (T : Set H) (D : ℕ), 0 < D ∧ T.Finite ∧ Subgroup.closure T = ⊤ ∧
        HasSuperPolynomialGrowth H ∧ (Group.ResiduallyFinite H ∨ IsSimpleGroup H) ∧
        ∀ n : ℕ, GrowthFunction T n ≤ GrowthFunction S (D * n)

/-- The growth lower bound for residually finite groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Group.ResiduallyFinite G →
    S.Finite → Subgroup.closure S = ⊤ → HasSuperPolynomialGrowth G →
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

/-- The growth lower bound for simple groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), IsSimpleGroup G →
    S.Finite → Subgroup.closure S = ⊤ → HasSuperPolynomialGrowth G →
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

-- The exponential case follows the proof of R1.H1 by @LordMike.
lemma exponential_lower_bound {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ c ^ n := by
  have hlog : 0 < Real.log c := Real.log_pos hc
  filter_upwards [eventually_ge_atTop ⌈(1 / Real.log c) ^ 2⌉₊] with n hn
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have hthreshold : (1 / Real.log c) ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hsqrt : 1 / Real.log c ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (one_div_nonneg.mpr hlog.le)]
    exact Real.sqrt_le_sqrt hthreshold
  have hscaled : 1 ≤ Real.sqrt n * Real.log c := (div_le_iff₀ hlog).mp hsqrt
  nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n),
    mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hscaled)]

theorem main : H1 → H2 → H3 → type_of% @GapConjecture.gap_conjecture := by
  intro structural residuallyFinite simple G _ S hfinite hgenerates hsuper
  by_cases hexp : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)
  · obtain ⟨c, hc, hgrowth⟩ := hexp
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [exponential_lower_bound hc, hgrowth] with n h₁ h₂
    simpa only [one_mul] using h₁.trans h₂
  obtain ⟨H, instH, hH⟩ := structural G S hfinite hgenerates hsuper hexp
  letI := instH
  obtain ⟨T, D, hD, hT, hTgen, hTsuper, hclass, hcompare⟩ := hH
  have hlower : ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction T (C * n) : ℝ) := by
    rcases hclass with hrf | hs
    · exact residuallyFinite H T hrf hT hTgen hTsuper
    · exact simple H T hs hT hTgen hTsuper
  obtain ⟨C, hC, hCbound⟩ := hlower
  refine ⟨D * C, Nat.mul_pos hD hC, ?_⟩
  filter_upwards [hCbound] with n hn
  rw [Nat.mul_assoc]
  exact hn.trans (by exact_mod_cast hcompare (C * n))

end OMA.R_GapConjecture_gap_conjecture_R3
