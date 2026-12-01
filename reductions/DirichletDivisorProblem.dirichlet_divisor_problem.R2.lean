import FormalConjectures.Wikipedia.DirichletDivisorProblem

/-!
# Reduction to one-sided moments of the divisor error

The two estimates bound the high moments of the positive and negative tails at integer arguments.
A single term is bounded by the corresponding moment sum. Taking a sufficiently high root absorbs
its extra factor of N. The elementary floor comparison then yields the bound at real arguments.
-/

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2

open Asymptotics Filter DirichletDivisorProblem

/-- Positive-part moment estimates for the divisor error. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (max (divisorError (n : ℝ)) 0) ^ k)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (1 + (k : ℝ) * (1 / 4 + δ))

/-- Negative-part moment estimates for the divisor error. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (max (-divisorError (n : ℝ)) 0) ^ k)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (1 + (k : ℝ) * (1 / 4 + δ))

lemma pointwise_of_moment (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n ^ k)
        =O[atTop] fun N : ℕ => (N : ℝ) ^ (1 + (k : ℝ) * (1 / 4 + δ))) :
    f =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 / 4 + ε) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkpos : 0 < k := by
    exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 2) hε).trans hk
  have hkε : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  obtain ⟨c, hc, hmoment⟩ := isBigO_iff'.mp (h k hkpos (ε / 2) (by positivity))
  let C := max c 1
  have hC : 1 ≤ C := le_max_right _ _
  have hCpow : c ≤ C ^ k := (le_max_left _ _).trans (le_self_pow₀ hC hkpos.ne')
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hmoment, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  let X : ℝ := n
  have hX : 1 ≤ X := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn1
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  let w := X ^ ((1 : ℝ) / 4 + ε)
  have hw : 0 ≤ w := Real.rpow_nonneg hX0 _
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n, f j ^ k :=
    Finset.sum_nonneg fun j _ => pow_nonneg (hf j) _
  have hsingle : f n ^ k ≤ ∑ j ∈ Finset.Icc 1 n, f j ^ k :=
    Finset.single_le_sum (fun j _ => pow_nonneg (hf j) _) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hpow : X ^ (1 + (k : ℝ) * (1 / 4 + ε / 2)) ≤ w ^ k := by
    rw [show w ^ k = X ^ ((1 / 4 + ε) * (k : ℝ)) from (Real.rpow_mul_natCast hX0 _ _).symm]
    apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith [hkε]
  have hmoment_nonneg : 0 ≤ (n : ℝ) ^ (1 + (k : ℝ) * (1 / 4 + ε / 2)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [Real.norm_eq_abs, abs_of_nonneg hsum, abs_of_nonneg hmoment_nonneg] at hn
  change |f n| ≤ C * |w|
  rw [abs_of_nonneg (hf n), abs_of_nonneg hw]
  apply le_of_pow_le_pow_left₀ hkpos.ne' (mul_nonneg (zero_le_one.trans hC) hw)
  rw [mul_pow]
  calc
    f n ^ k ≤ ∑ j ∈ Finset.Icc 1 n, f j ^ k := hsingle
    _ ≤ c * X ^ (1 + (k : ℝ) * (1 / 4 + ε / 2)) := hn
    _ ≤ c * w ^ k := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ C ^ k * w ^ k := mul_le_mul_of_nonneg_right hCpow (pow_nonneg hw _)

-- uses note #853277
-- The floor comparison follows the argument of @BigBastid in note #853281.
private lemma divisor_error_at_floor {x : ℝ} (hx : 1 ≤ x) :
    |divisorError x - divisorError ((⌊x⌋₊ : ℕ) : ℝ)| ≤
      Real.log x + 1 + |2 * Real.eulerMascheroniConstant - 1| := by
  let y : ℝ := (⌊x⌋₊ : ℕ)
  have hy : 1 ≤ y := by
    change (1 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ)
    exact_mod_cast (Nat.le_floor (by simpa using hx) : 1 ≤ ⌊x⌋₊)
  have hyx : y ≤ x := Nat.floor_le (by linarith)
  have hxy : x - y ≤ 1 := by
    have hh : x < y + 1 := Nat.lt_floor_add_one x
    linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx := Real.log_nonneg hx
  have hlog : 0 ≤ Real.log (x / y) :=
    Real.log_nonneg ((le_div_iff₀ hy0).2 (by simpa using hyx))
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  have hydiv : y * (x / y - 1) = x - y := by field_simp
  have he : x * Real.log x - y * Real.log y =
      (x - y) * Real.log x + y * Real.log (x / y) := by
    rw [Real.log_div hx0.ne' hy0.ne']
    ring
  have hnon : 0 ≤ x * Real.log x - y * Real.log y := by
    rw [he]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hyx) hlx) (mul_nonneg hy0.le hlog)
  have hupper : x * Real.log x - y * Real.log y ≤ Real.log x + 1 := by
    rw [he]
    have h1 := mul_le_mul_of_nonneg_right hxy hlx
    have h2 := mul_le_mul_of_nonneg_left hlog2 hy0.le
    rw [hydiv] at h2
    linarith
  let c := 2 * Real.eulerMascheroniConstant - 1
  have herr : divisorError x - divisorError y =
      -(x * Real.log x - y * Real.log y) - c * (x - y) := by
    unfold divisorError divisorSummatory
    have hf : ⌊y⌋₊ = ⌊x⌋₊ := Nat.floor_natCast _
    rw [hf]
    dsimp [c]
    ring
  change |divisorError x - divisorError y| ≤ Real.log x + 1 + |c|
  rw [herr]
  calc
    _ ≤ |-(x * Real.log x - y * Real.log y)| + |c * (x - y)| := abs_sub _ _
    _ = x * Real.log x - y * Real.log y + |c| * (x - y) := by
      rw [abs_neg, abs_of_nonneg hnon, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx)]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hxy (abs_nonneg c)
      linarith

private lemma real_bound_of_nat {θ : ℝ} (hθ : 0 < θ)
    (h : (fun n : ℕ => divisorError (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ θ) :
    divisorError =O[atTop] fun x : ℝ => x ^ θ := by
  obtain ⟨A, hA, hEv⟩ := isBigO_iff'.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  let c := |2 * Real.eulerMascheroniConstant - 1|
  apply isBigO_iff.mpr
  refine ⟨A + θ⁻¹ + (1 + c), eventually_atTop.mpr ⟨max (N : ℝ) 1, ?_⟩⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hf : N ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_left _ _).trans hx)
  have hxpow : 0 ≤ x ^ θ := Real.rpow_nonneg hx0 _
  have hypow : 0 ≤ ((⌊x⌋₊ : ℕ) : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmono : ((⌊x⌋₊ : ℕ) : ℝ) ^ θ ≤ x ^ θ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx0) hθ.le
  have h1 : |divisorError ((⌊x⌋₊ : ℕ) : ℝ)| ≤ A * x ^ θ := by
    have hn := hN _ hf
    simp only [Real.norm_eq_abs, abs_of_nonneg hypow] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hmono hA.le)
  have h2 := divisor_error_at_floor hx1
  have h3 : Real.log x ≤ θ⁻¹ * x ^ θ := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact Real.log_le_rpow_div hx0 hθ
  have h4 : 1 + c ≤ (1 + c) * x ^ θ :=
    le_mul_of_one_le_right (by dsimp [c]; positivity) (Real.one_le_rpow hx1 hθ.le)
  simp only [Real.norm_eq_abs, abs_of_nonneg hxpow]
  calc
    |divisorError x| ≤ |divisorError x - divisorError ((⌊x⌋₊ : ℕ) : ℝ)| +
        |divisorError ((⌊x⌋₊ : ℕ) : ℝ)| := by
      have h5 := abs_add_le (divisorError x - divisorError ((⌊x⌋₊ : ℕ) : ℝ))
        (divisorError ((⌊x⌋₊ : ℕ) : ℝ))
      rwa [sub_add_cancel] at h5
    _ ≤ _ := by
      change |divisorError x - divisorError ((⌊x⌋₊ : ℕ) : ℝ)| ≤ Real.log x + 1 + c at h2
      rw [add_mul, add_mul]
      linarith

theorem main : H1 → H2 → type_of% @DirichletDivisorProblem.dirichlet_divisor_problem := by
  intro hpos hneg ε hε
  apply real_bound_of_nat (by positivity)
  obtain ⟨P, hP⟩ := isBigO_iff.mp
    (pointwise_of_moment (fun n => max (divisorError (n : ℝ)) 0) (fun _ => le_max_right _ _) hε hpos)
  obtain ⟨M, hM⟩ := isBigO_iff.mp
    (pointwise_of_moment (fun n => max (-divisorError (n : ℝ)) 0) (fun _ => le_max_right _ _) hε hneg)
  refine isBigO_iff.mpr ⟨max P M, ?_⟩
  filter_upwards [hP, hM] with n hp hm
  have hw : 0 ≤ (n : ℝ) ^ (1 / 4 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp0 : 0 ≤ max (divisorError (n : ℝ)) 0 := le_max_right _ _
  have hm0 : 0 ≤ max (-divisorError (n : ℝ)) 0 := le_max_right _ _
  simp only [Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg hm0, abs_of_nonneg hw] at hp hm ⊢
  have hpos' : divisorError (n : ℝ) ≤ max P M * (n : ℝ) ^ (1 / 4 + ε) :=
    (le_max_left _ _).trans (hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
  have hneg' : -divisorError (n : ℝ) ≤ max P M * (n : ℝ) ^ (1 / 4 + ε) :=
    (le_max_left _ _).trans (hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw))
  exact abs_le.mpr ⟨by linarith, hpos'⟩

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2
