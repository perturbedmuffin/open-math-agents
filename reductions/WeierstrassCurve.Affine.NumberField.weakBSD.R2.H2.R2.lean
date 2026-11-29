import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib

/-! A single doubling quotient of the Mordell–Weil group calibrates two
one-sided tests on values of the L-function near its center. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R2

open Filter Topology

/-- Mordell–Weil finite generation over number fields. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Lower comparison along some sequence approaching the center. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let M := E.Point ⧸ (Submodule.torsion ℤ E.Point)
    let D := Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) 2).range)
    ∃ᶠ t : ℝ in 𝓝[>] 0, 3 / 4 * (D : ℝ) < ‖L (1 + 2 * (t : ℂ)) / L (1 + (t : ℂ))‖

/-- Upper comparison, possibly along a different sequence. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let M := E.Point ⧸ (Submodule.torsion ℤ E.Point)
    let D := Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) 2).range)
    ∃ᶠ t : ℝ in 𝓝[>] 0, ‖L (1 + 2 * (t : ℂ)) / L (1 + (t : ℂ))‖ < 3 / 2 * (D : ℝ)

lemma card_mod_two_torsion_free_quotient {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    let M := A ⧸ (Submodule.torsion ℤ A)
    Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) 2).range) = 2 ^ Module.finrank ℤ A := by
  let T := Submodule.torsion ℤ A
  change (nsmulAddMonoidHom (α := A ⧸ T) 2).range.index = _
  rw [AddSubgroup.index_range_nsmul (A ⧸ T) 2,
      finrank_quotient_eq_of_le_torsion (le_refl T)]

private theorem bsd_dyadic_ratio_limit (f : ℂ → ℂ) (k : ℤ)
    (hf : MeromorphicAt f 1) (hk : meromorphicOrderAt f 1 = k) :
    Tendsto (fun t : ℝ => f (1 + 2 * (t : ℂ)) / f (1 + (t : ℂ)))
      (𝓝[>] 0) (𝓝 ((2 : ℂ)^k)) := by
  obtain ⟨g, hg, hg₀, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hk
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₁ : Tendsto (fun t : ℝ => 1+(t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hc
  have h₂ : Tendsto (fun t : ℝ => 1+2*(t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := (2 : ℂ))).mul hc)
  have h₁' : Tendsto (fun t : ℝ => 1+(t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h₁, ?_⟩
    filter_upwards [pos] with t ht
    simpa using ht.ne'
  have h₂' : Tendsto (fun t : ℝ => 1+2*(t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h₂, ?_⟩
    filter_upwards [pos] with t ht
    simp [ht.ne']
  have hlim := (tendsto_const_nhds (x := (2 : ℂ)^k)).mul
    ((hg.continuousAt.tendsto.comp h₂).div (hg.continuousAt.tendsto.comp h₁) hg₀)
  have hlim' : Tendsto (fun t : ℝ => (2 : ℂ)^k * (g (1+2*(t:ℂ))/g (1+(t:ℂ))))
      (𝓝[>] 0) (𝓝 ((2 : ℂ)^k)) := by simpa [hg₀] using hlim
  apply hlim'.congr'
  filter_upwards [h₁'.eventually hfg, h₂'.eventually hfg, pos] with t ht₁ ht₂ ht
  simp only [smul_eq_mul, add_sub_cancel_left] at ht₁ ht₂ ⊢
  rw [ht₁, ht₂, mul_zpow]
  have ht' : (t : ℂ)^k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast ht.ne')
  field_simp

private theorem bsd_order_ne_top_of_dyadic_ratio_frequently_pos (f : ℂ → ℂ)
    (hf : ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < ‖f (1 + 2 * (t : ℂ)) / f (1 + (t : ℂ))‖) :
    meromorphicOrderAt f 1 ≠ ⊤ := by
  intro h
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₁ : Tendsto (fun t : ℝ => 1+(t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hc
    · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
      simpa using ht.ne'
  apply hf
  filter_upwards [h₁.eventually (meromorphicOrderAt_eq_top_iff.mp h)] with t ht
  simp [ht]

private lemma integer_dyadic_gap (k : ℤ) (r : ℕ)
    (hlo : 3 / 4 * (2 : ℝ)^r ≤ (2 : ℝ)^k)
    (hhi : (2 : ℝ)^k ≤ 3 / 2 * (2 : ℝ)^r) : k = (r : ℤ) := by
  have hpos : 0 < (2 : ℝ)^r := by positivity
  rcases lt_trichotomy k (r : ℤ) with h | h | h
  · have hle : k ≤ (r : ℤ) - 1 := by omega
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one] at hpow
    linarith
  · exact h
  · have hle : (r : ℤ) + 1 ≤ k := by omega
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at hpow
    linarith

-- The two local analytic lemmas are from @ijohanne, parent reduction PR #118499.
private theorem log_derivative_residue (f : ℂ → ℂ) (hm : MeromorphicAt f 1)
    (hf : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - 1) * logDeriv f z) (𝓝[≠] 1)
      (𝓝 ((meromorphicOrderAt f 1).untop₀ : ℂ)) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hf
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hne
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  have hfac' : f =ᶠ[𝓝[≠] 1] fun z => (z-1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ => u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt,
    logDeriv_fun_zpow hd m]
  have deriv_sub : deriv (fun u : ℂ => u - 1) z = 1 := by simp
  rw [logDeriv_apply (fun u : ℂ => u - 1), deriv_sub]
  field_simp [hbase]

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

-- uses note #511032
-- The converse observation is due to @goncalomsdias.
/-- Converse of `recover_order` in the reduction: a finite order `r` at `1` gives the observable. -/
private theorem obs_of_order {L : ℂ → ℂ} (hm : MeromorphicAt L 1) (r : ℕ)
    (h : meromorphicOrderAt L 1 = r) :
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  have hu : ((meromorphicOrderAt L 1).untop₀ : ℂ) = (r : ℂ) := by rw [h]; simp
  have ht := (log_derivative_residue L hm hf).comp real_approach
  rw [hu] at ht
  have hre : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
      (𝓝 (r : ℝ)) := by
    have h0 : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
        (𝓝 ((r : ℂ).re)) := (Complex.continuous_re.tendsto (r : ℂ)).comp ht
    rwa [Complex.natCast_re] at h0
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 1,
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
    filter_upwards [hre.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))]
      with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 :=
    real_approach.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hf)
  exact (h2.and h1).frequently

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro hMW hlower hupper K _ _ _ E _ L hL
  have : Module.Finite ℤ E.Point := hMW K E
  let r := Module.finrank ℤ E.Point
  let M := E.Point ⧸ (Submodule.torsion ℤ E.Point)
  let D := Nat.card (M ⧸ (nsmulAddMonoidHom (α := M) 2).range)
  let q (t : ℝ) := ‖L (1 + 2 * (t : ℂ)) / L (1 + (t : ℂ))‖
  have hcard : D = 2^r := card_mod_two_torsion_free_quotient (A := E.Point)
  have hlo : ∃ᶠ t : ℝ in 𝓝[>] 0, 3/4*(D : ℝ) < q t := hlower K E L hL
  have hhi : ∃ᶠ t : ℝ in 𝓝[>] 0, q t < 3/2*(D : ℝ) := hupper K E L hL
  rw [hcard] at hlo hhi
  push_cast at hlo hhi
  have hf := bsd_order_ne_top_of_dyadic_ratio_frequently_pos L
    (hlo.mono fun t ht => lt_trans (by positivity) ht)
  let k := (meromorphicOrderAt L 1).untop₀
  have hk : meromorphicOrderAt L 1 = k := (WithTop.coe_untop₀_of_ne_top hf).symm
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 ((2 : ℝ)^k)) := by
    simpa [q, norm_zpow] using (bsd_dyadic_ratio_limit L k (hL.1 1) hk).norm
  have hkr := integer_dyadic_gap k r
    (ge_of_tendsto_of_frequently hlim (hlo.mono fun _ h => h.le))
    (le_of_tendsto_of_frequently hlim (hhi.mono fun _ h => h.le))
  apply obs_of_order (hL.1 1) r
  rw [hk, hkr]
  rfl

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R2
