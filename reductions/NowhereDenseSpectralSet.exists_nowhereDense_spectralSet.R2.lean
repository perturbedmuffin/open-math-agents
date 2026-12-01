import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling

/-!
# Spectral sets and weak tiling: Jorgensen–Pedersen Fourier-tiling reduction

Splits `NowhereDenseSpectralSet.exists_nowhereDense_spectralSet` into two genuine, logically
equivalent parts (avoiding the false `tilesByTranslation` strengthening):

* `H1` (completeness of all exponential characters): on any bounded measurable subset
  `Ω ⊆ ℝ^d`, the closed linear span of `{e_ξ : ξ ∈ ℝ^d}` is all of `L^2(Ω)`.
* `H2` (Fourier-tiling core): there exist `d ≥ 2`, a bounded measurable nowhere dense set
  `Ω ⊆ ℝ^d` of positive measure, and a set `Λ ⊆ ℝ^d` whose exponentials are pairwise orthogonal
  on `Ω` and satisfy the Parseval / Fourier-tiling identity
  `∑' λ : Λ, ‖∫ x in Ω, e_{ξ - λ}(x)‖^2 = (volume Ω).toReal ^ 2` for every `ξ ∈ ℝ^d`.

`main` proves the Hilbert-space Bessel/Parseval assembly directly: pairwise orthogonality and
the Parseval identity force every `e_ξ` into the closed span of `{e_λ : λ ∈ Λ}`, which by `H1`
is all of `L^2(Ω)`.
-/

-- Reduction NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R2 of Spectral sets and weak tiling — exists nowhereDense spectralSet
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-- Density of exponential characters: on any bounded measurable set `Ω ⊆ ℝ^d`,
the exponential characters `{e_ξ : ξ ∈ ℝ^d}` span a dense subspace of `L^2(Ω)`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)) (hΩ : volume Ω ≠ ⊤),
    Bornology.IsBounded Ω → MeasurableSet Ω →
    Submodule.topologicalClosure
      (Submodule.span ℂ (Set.range fun ξ : Fin d → ℝ =>
        MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ))) = ⊤

/-- Fourier-tiling formulation of KLM Problem 7.1: there exist `d ≥ 2`, a bounded measurable
nowhere dense set `Ω ⊆ ℝ^d` of positive measure, and a frequency set `Λ ⊆ ℝ^d` whose exponentials
are pairwise orthogonal on `Ω` and satisfy the Jorgensen–Pedersen Parseval identity. -/
def H2 : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧
    ∃ Ω : Set (Fin d → ℝ), Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧
      IsNowhereDense Ω ∧ 0 < volume Ω ∧
      ∃ Λ : Set (Fin d → ℝ),
        (∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
          ∫ x in Ω, exponentialCharacter (ξ₂ - ξ₁) x = 0) ∧
        (∀ ξ : Fin d → ℝ,
          (∑' lam : Λ, ‖∫ x in Ω, exponentialCharacter (ξ - lam.1) x‖ ^ 2) =
            ((volume Ω).toReal) ^ 2)

lemma conj_mul_exponentialCharacter {d : ℕ} (ξ₁ ξ₂ x : Fin d → ℝ) :
    conj (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x =
      exponentialCharacter (ξ₂ - ξ₁) x := by
  unfold exponentialCharacter
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have hreal : ∀ (ξ : Fin d → ℝ),
      conj ((∑ i : Fin d, ξ i * x i : ℝ) : ℂ) = ((∑ i : Fin d, ξ i * x i : ℝ) : ℂ) :=
    fun ξ => Complex.conj_ofReal _
  have hsum : (∑ i : Fin d, (ξ₂ - ξ₁) i * x i : ℝ) =
      (∑ i : Fin d, ξ₂ i * x i) - (∑ i : Fin d, ξ₁ i * x i) := by
    simp [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hconj :
      conj (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, ξ₁ i * x i : ℝ) : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, ξ₁ i * x i : ℝ) : ℂ)) := by
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, hsum]
  push_cast
  ring

lemma inner_exponentialCharacter_toLp {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : volume Ω ≠ ⊤) (ξ₁ ξ₂ : Fin d → ℝ) :
    ⟪MeasureTheory.MemLp.toLp (exponentialCharacter ξ₁) (exponentialCharacter_memLp hΩ ξ₁),
      MeasureTheory.MemLp.toLp (exponentialCharacter ξ₂) (exponentialCharacter_memLp hΩ ξ₂)⟫_ℂ =
      ∫ x in Ω, exponentialCharacter (ξ₂ - ξ₁) x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ ξ₁),
    MeasureTheory.MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ ξ₂)] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply', conj_mul_exponentialCharacter]

lemma inner_self_exponentialCharacter_toLp {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : volume Ω ≠ ⊤) (ξ : Fin d → ℝ) :
    ⟪MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ),
      MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ)⟫_ℂ =
      ((volume Ω).toReal : ℂ) := by
  rw [inner_exponentialCharacter_toLp hΩ ξ ξ]
  have h1 : ∀ x : Fin d → ℝ, exponentialCharacter (ξ - ξ) x = 1 := by
    intro x
    unfold exponentialCharacter
    simp
  simp_rw [h1]
  rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]
  rfl

lemma norm_sq_exponentialCharacter_toLp {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : volume Ω ≠ ⊤) (ξ : Fin d → ℝ) :
    ‖MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ)‖ ^ 2 =
      (volume Ω).toReal := by
  have h := inner_self_exponentialCharacter_toLp hΩ ξ
  have hre : RCLike.re
      ⟪MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ),
        MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ ξ)⟫_ℂ =
      (volume Ω).toReal := by
    rw [h]
    simp
  rw [inner_self_eq_norm_sq] at hre
  exact hre

theorem main : H1 → H2 → type_of% @NowhereDenseSpectralSet.exists_nowhereDense_spectralSet := by
  intro h1 h2
  rcases h2 with ⟨d, hd, Ω, hbdd, hmeas, hnd, hpos, Λ, horth, hparseval⟩
  refine ⟨d, hd, Ω, hbdd, hmeas, hnd, hpos, Λ, hmeas.nullMeasurableSet, hpos, ?_⟩
  have hΩ_finite : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
  refine ⟨hΩ_finite, ?_, ?_⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hne
    rw [inner_exponentialCharacter_toLp hΩ_finite ξ₁ ξ₂]
    exact horth ξ₁ hξ₁ ξ₂ hξ₂ hne
  · let e : (Fin d → ℝ) → MeasureTheory.Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
      MeasureTheory.MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_finite ξ)
    let K : Submodule ℂ (MeasureTheory.Lp ℂ 2 (volume.restrict Ω)) :=
      Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (lam : Λ) => e lam.1))
    change K = ⊤
    have hc_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hΩ_finite
    have hc_ne : ((volume Ω).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have he_orth : ∀ (lam₁ lam₂ : Λ), lam₁ ≠ lam₂ → ⟪e lam₁.1, e lam₂.1⟫_ℂ = 0 := by
      intro lam₁ lam₂ hne
      rw [inner_exponentialCharacter_toLp hΩ_finite lam₁.1 lam₂.1]
      exact horth lam₁.1 lam₁.2 lam₂.1 lam₂.2 (fun h => hne (Subtype.ext h))
    have he_mem : ∀ ξ : Fin d → ℝ, e ξ ∈ K := by
      intro ξ
      let c : ℝ := (volume Ω).toReal
      let f : Λ → ℝ := fun lam => ‖⟪e lam.1, e ξ⟫_ℂ‖ ^ 2
      have hf_eq : ∀ lam : Λ, f lam = ‖∫ x in Ω, exponentialCharacter (ξ - lam.1) x‖ ^ 2 := by
        intro lam
        dsimp [f, e]
        rw [inner_exponentialCharacter_toLp hΩ_finite lam.1 ξ]
      have hbessel : ∀ F : Finset Λ,
          let w : MeasureTheory.Lp ℂ 2 (volume.restrict Ω) :=
            ∑ lam ∈ F, (((c : ℂ)⁻¹ * ⟪e lam.1, e ξ⟫_ℂ) • e lam.1)
          ‖e ξ - w‖ ^ 2 = c - c⁻¹ * ∑ lam ∈ F, f lam := by
        intro F
        dsimp only
        set w : MeasureTheory.Lp ℂ 2 (volume.restrict Ω) :=
          ∑ lam ∈ F, (((c : ℂ)⁻¹ * ⟪e lam.1, e ξ⟫_ℂ) • e lam.1)
        have hw_inner : ⟪e ξ, w⟫_ℂ = ((c⁻¹ * ∑ lam ∈ F, f lam : ℝ) : ℂ) := by
          rw [inner_sum]
          have hterm : ∀ lam ∈ F,
              ⟪e ξ, (((c : ℂ)⁻¹ * ⟪e lam.1, e ξ⟫_ℂ) • e lam.1)⟫_ℂ =
                ((c⁻¹ * f lam : ℝ) : ℂ) := by
            intro lam _
            have hsymm : ⟪e ξ, e lam.1⟫_ℂ = conj ⟪e lam.1, e ξ⟫_ℂ :=
              (inner_conj_symm (e ξ) (e lam.1)).symm
            rw [inner_smul_right, hsymm]
            have hmul : ⟪e lam.1, e ξ⟫_ℂ * conj ⟪e lam.1, e ξ⟫_ℂ = ((f lam : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc
              (c : ℂ)⁻¹ * ⟪e lam.1, e ξ⟫_ℂ * conj ⟪e lam.1, e ξ⟫_ℂ
                  = (c : ℂ)⁻¹ * (⟪e lam.1, e ξ⟫_ℂ * conj ⟪e lam.1, e ξ⟫_ℂ) := by ring
              _ = (c : ℂ)⁻¹ * ((f lam : ℝ) : ℂ) := by rw [hmul]
              _ = ((c⁻¹ * f lam : ℝ) : ℂ) := by push_cast; rfl
          rw [Finset.sum_congr rfl hterm]
          push_cast
          rw [Finset.mul_sum]
        have hw_norm_sq : ‖w‖ ^ 2 = c⁻¹ * ∑ lam ∈ F, f lam := by
          have hww : ⟪w, w⟫_ℂ = ((c⁻¹ * ∑ lam ∈ F, f lam : ℝ) : ℂ) := by
            rw [sum_inner]
            have hterm : ∀ lam₁ ∈ F,
                ⟪(((c : ℂ)⁻¹ * ⟪e lam₁.1, e ξ⟫_ℂ) • e lam₁.1), w⟫_ℂ =
                  ((c⁻¹ * f lam₁ : ℝ) : ℂ) := by
              intro lam₁ hlam₁
              rw [inner_sum, Finset.sum_eq_single lam₁]
              · rw [inner_smul_left, inner_smul_right, inner_self_exponentialCharacter_toLp hΩ_finite lam₁.1]
                have hconj_c : conj ((c : ℂ)⁻¹) = (c : ℂ)⁻¹ := by
                  rw [map_inv₀, Complex.conj_ofReal]
                have hmul : conj ⟪e lam₁.1, e ξ⟫_ℂ * ⟪e lam₁.1, e ξ⟫_ℂ = ((f lam₁ : ℝ) : ℂ) := by
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                calc
                  conj ((c : ℂ)⁻¹ * ⟪e lam₁.1, e ξ⟫_ℂ) * ((c : ℂ)⁻¹ * ⟪e lam₁.1, e ξ⟫_ℂ * (c : ℂ))
                      = (c : ℂ)⁻¹ * ((c : ℂ)⁻¹ * (c : ℂ)) * (conj ⟪e lam₁.1, e ξ⟫_ℂ * ⟪e lam₁.1, e ξ⟫_ℂ) := by
                          rw [map_mul, hconj_c]; ring
                  _ = (c : ℂ)⁻¹ * 1 * ((f lam₁ : ℝ) : ℂ) := by
                          rw [inv_mul_cancel₀ hc_ne, hmul]
                  _ = ((c⁻¹ * f lam₁ : ℝ) : ℂ) := by push_cast; ring
              · intro lam₂ _ hne
                rw [inner_smul_left, inner_smul_right, he_orth lam₁ lam₂ hne.symm]
                simp
              · intro hnot
                exact absurd hlam₁ hnot
            rw [Finset.sum_congr rfl hterm]
            push_cast
            rw [Finset.mul_sum]
          have hre : RCLike.re ⟪w, w⟫_ℂ = c⁻¹ * ∑ lam ∈ F, f lam := by
            rw [hww]
            simp
          rw [inner_self_eq_norm_sq] at hre
          exact hre
        rw [norm_sub_sq (𝕜 := ℂ), norm_sq_exponentialCharacter_toLp hΩ_finite ξ, hw_inner, hw_norm_sq]
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        ring
      have hf_nonneg : 0 ≤ f := fun lam => sq_nonneg _
      have hf_sum_le : ∀ F : Finset Λ, ∑ lam ∈ F, f lam ≤ c ^ 2 := by
        intro F
        have h0 : 0 ≤ c - c⁻¹ * ∑ lam ∈ F, f lam := by
          rw [← hbessel F]
          exact sq_nonneg _
        have h1 : c⁻¹ * ∑ lam ∈ F, f lam ≤ c := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        have hcancel : c * (c⁻¹ * ∑ lam ∈ F, f lam) = ∑ lam ∈ F, f lam := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        rw [hcancel] at h2
        simpa [sq] using h2
      have hf_summable : Summable f := summable_of_sum_le hf_nonneg hf_sum_le
      have hf_hasSum : HasSum f (c ^ 2) := by
        have htsum : (∑' lam : Λ, f lam) = c ^ 2 := by
          simpa [hf_eq, c] using hparseval ξ
        rw [← htsum]
        exact hf_summable.hasSum
      change e ξ ∈ closure (Submodule.span ℂ (Set.range fun (lam : Λ) => e lam.1) : Set _)
      rw [Metric.mem_closure_iff]
      intro ε hε
      have htend : Filter.Tendsto (fun F : Finset Λ => ∑ lam ∈ F, f lam) Filter.atTop (nhds (c ^ 2)) :=
        hf_hasSum
      rw [Metric.tendsto_atTop] at htend
      rcases htend (c * ε ^ 2) (by positivity) with ⟨F, hF⟩
      have hdist : dist (∑ lam ∈ F, f lam) (c ^ 2) < c * ε ^ 2 := hF F le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      let w : MeasureTheory.Lp ℂ 2 (volume.restrict Ω) :=
        ∑ lam ∈ F, (((c : ℂ)⁻¹ * ⟪e lam.1, e ξ⟫_ℂ) • e lam.1)
      refine ⟨w, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun lam _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩)
      · rw [dist_eq_norm]
        have hsq : ‖e ξ - w‖ ^ 2 < ε ^ 2 := by
          rw [hbessel F]
          have hdiff : c ^ 2 - ∑ lam ∈ F, f lam < c * ε ^ 2 := by linarith [hdist.1]
          have hdiv := mul_lt_mul_of_pos_left hdiff (inv_pos.mpr hc_pos)
          have hlhs : c⁻¹ * (c ^ 2 - ∑ lam ∈ F, f lam) = c - c⁻¹ * ∑ lam ∈ F, f lam := by
            field_simp [hc_pos.ne']
          have hrhs : c⁻¹ * (c * ε ^ 2) = ε ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          linarith
        nlinarith [norm_nonneg (e ξ - w)]
    have hspan_le : Submodule.span ℂ (Set.range e) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨ξ, rfl⟩
      exact he_mem ξ
    have htop_le : Submodule.topologicalClosure (Submodule.span ℂ (Set.range e)) ≤ K :=
      Submodule.topologicalClosure_minimal (Submodule.span ℂ (Set.range e)) hspan_le
        (Submodule.isClosed_topologicalClosure _)
    rw [h1 d Ω hΩ_finite hbdd hmeas] at htop_le
    exact top_le_iff.mp htop_le

end OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R2
