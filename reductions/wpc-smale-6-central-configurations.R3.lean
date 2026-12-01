import OMAStatements.S_wpc_smale_6_central_configurations

-- Reduction wpc-smale-6-central-configurations.R3 of Smale's 6th problem: finiteness of central configurations
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wpc_smale_6_central_configurations_R3

open Finset OMA.S_wpc_smale_6_central_configurations

-- Shub's compactness lemma gives compactness in this slice after the first two
-- bodies fix the translation, scale and rotation (Moeckel, Lectures, Proposition 15).
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) →
    IsCompact {q : Fin (n + 2) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}

-- Isolation in the range of the small-body finiteness theorems.
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) → n + 2 ≤ 5 →
    IsDiscrete {q : Fin (n + 2) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}

-- Local isolation for six or more bodies, including singular configurations.
def H3 : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) → 6 ≤ n + 2 →
    IsDiscrete {q : Fin (n + 2) → ℂ | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}

private theorem similarity_preserves_central {n : ℕ} {m : Fin (n + 2) → ℝ}
    (hm : ∀ i, 0 < m i) {q : Fin (n + 2) → ℂ} (hq : IsCentralConfiguration m q)
    (a b : ℂ) (ha : a ≠ 0) : IsCentralConfiguration m (fun i ↦ a * q i + b) := by
  obtain ⟨hInject, l, hForce⟩ := hq
  have hTotal : (∑ i, m i) ≠ 0 :=
    ne_of_gt (sum_pos (fun i _ ↦ hm i) univ_nonempty)
  have hTotalC : (↑(∑ i, m i) : ℂ) ≠ 0 := by exact_mod_cast hTotal
  have hWeighted :
      (∑ i, (m i : ℂ) * (a * q i + b)) =
        a * (∑ i, (m i : ℂ) * q i) + (↑(∑ i, m i) : ℂ) * b := by
    rw [mul_sum, Complex.ofReal_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hCentre : centreOfMass m (fun i ↦ a * q i + b) = a * centreOfMass m q + b := by
    simp only [centreOfMass, Complex.real_smul, Complex.ofReal_inv, hWeighted]
    field_simp [hTotalC]
  have hSub (x y : ℂ) : a * x + b - (a * y + b) = a * (x - y) := by ring
  have hForceC (i : Fin (n + 2)) :
      (∑ j ∈ univ.erase i, ((m j / ‖q j - q i‖ ^ 3 : ℝ) : ℂ) * (q j - q i)) =
        (l : ℂ) * (q i - centreOfMass m q) := by
    simpa only [Complex.real_smul] using hForce i
  refine ⟨fun i j h ↦ hInject (mul_left_cancel₀ ha (add_right_cancel h)),
    l / ‖a‖ ^ 3, fun i ↦ ?_⟩
  simp only [hCentre, hSub, norm_mul, mul_pow, Complex.real_smul]
  calc
    _ = (a / ((‖a‖ ^ 3 : ℝ) : ℂ)) *
        (∑ j ∈ univ.erase i, ((m j / ‖q j - q i‖ ^ 3 : ℝ) : ℂ) * (q j - q i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [hForceC]
      push_cast
      simp only [div_eq_mul_inv]
      ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_smale_6_central_configurations.main := by
  classical
  intro hCompact hSmall hLarge n m hm
  cases n with
  | zero =>
    refine ⟨{fun _ ↦ 0}, fun q _ ↦ ⟨fun _ ↦ 0, by simp, 1, 0, one_ne_zero, ?_⟩⟩
    exact fun i ↦ Fin.elim0 i
  | succ n =>
    cases n with
    | zero =>
      refine ⟨{fun _ ↦ 0}, fun q _ ↦ ⟨fun _ ↦ 0, by simp, 1, q 0, one_ne_zero, ?_⟩⟩
      intro i
      have hi : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        change i.val = 0
        omega
      subst i
      simp
    | succ n =>
      let S : Set (Fin (n + 2) → ℂ) :=
        {q | IsCentralConfiguration m q ∧ q 0 = 0 ∧ q 1 = 1}
      have hDiscrete : IsDiscrete S := by
        by_cases hs : n + 2 ≤ 5
        · exact hSmall n m hm hs
        · exact hLarge n m hm (by omega)
      have hFinite : S.Finite := (hCompact n m hm).finite hDiscrete
      refine ⟨hFinite.toFinset, fun q hq ↦ ?_⟩
      let a : ℂ := q 1 - q 0
      have hOneNeZero : (1 : Fin (n + 2)) ≠ 0 := by
        intro h
        have hVal := congrArg Fin.val h
        change 1 % (n + 2) = 0 at hVal
        rw [Nat.mod_eq_of_lt (by omega)] at hVal
        omega
      have ha : a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hOneNeZero (hq.1 h))
      let p : Fin (n + 2) → ℂ := fun i ↦ a⁻¹ * q i + -(a⁻¹ * q 0)
      have hp : IsCentralConfiguration m p :=
        similarity_preserves_central hm hq _ _ (inv_ne_zero ha)
      have hp0 : p 0 = 0 := by simp [p]
      have hp1 : p 1 = 1 := by
        calc
          p 1 = a⁻¹ * a := by dsimp [p, a]; ring
          _ = 1 := inv_mul_cancel₀ ha
      refine ⟨p, hFinite.mem_toFinset.mpr ⟨hp, hp0, hp1⟩, a, q 0, ha, fun i ↦ ?_⟩
      dsimp [p]
      field_simp [ha]
      <;> ring

end OMA.R_wpc_smale_6_central_configurations_R3
