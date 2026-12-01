import OMAStatements.S_oeis_a401670

-- Reduction oeis-a401670.R1 of A401670: Number of domicule tilings of a 2n X 2n toroidal grid.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a401670_R1

open Filter OMA.S_oeis_a401670
open scoped Topology

private theorem offset_lt_three {x y : ℕ} (h : Nat.dist y x ≤ 1) : y + 1 - x < 3 := by
  unfold Nat.dist at h
  omega

private theorem eq_of_offset_eq {x y z : ℕ} (hy : Nat.dist y x ≤ 1) (hz : Nat.dist z x ≤ 1)
    (h : y + 1 - x = z + 1 - x) : y = z := by
  unfold Nat.dist at hy hz
  omega

private theorem free_count_bound (n : ℕ) : tilingCount false n ≤ 9 ^ (4 * n ^ 2) := by
  let T := {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Near false n (mate u).1 u.1 ∧ Near false n (mate u).2 u.2}
  have near_iff (x y : Fin (2 * n)) : Near false n x y ↔ Nat.dist x.val y.val ≤ 1 := by
    simp [Near]
  let encode (t : T) (u : Cell n) : Fin 3 × Fin 3 :=
    (⟨(t.val u).1.val + 1 - u.1.val, offset_lt_three ((near_iff _ _).mp (t.prop.2 u).2.1)⟩,
      ⟨(t.val u).2.val + 1 - u.2.val, offset_lt_three ((near_iff _ _).mp (t.prop.2 u).2.2)⟩)
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    funext u
    apply Prod.ext
    · apply Fin.ext
      exact eq_of_offset_eq ((near_iff _ _).mp (a.prop.2 u).2.1) ((near_iff _ _).mp (b.prop.2 u).2.1)
        (congrArg (fun f : Cell n → Fin 3 × Fin 3 => (f u).1.val) hab)
    · apply Fin.ext
      exact eq_of_offset_eq ((near_iff _ _).mp (a.prop.2 u).2.2) ((near_iff _ _).mp (b.prop.2 u).2.2)
        (congrArg (fun f : Cell n → Fin 3 × Fin 3 => (f u).2.val) hab)
  have hcard := Nat.card_le_card_of_injective encode hinj
  change tilingCount false n ≤ Nat.card ((Fin (2 * n) × Fin (2 * n)) → Fin 3 × Fin 3) at hcard
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  convert hcard using 2 <;> ring

private theorem entropy_le (n : ℕ) :
    Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ) ^ 2) ≤ Real.log 9 := by
  have h9 : 0 ≤ Real.log (9 : ℝ) := Real.log_nonneg (by norm_num)
  by_cases hn : n = 0
  · simpa [hn] using h9
  by_cases hzero : tilingCount false n = 0
  · simpa [hzero] using h9
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero)
    (show (tilingCount false n : ℝ) ≤ (9 : ℝ) ^ (4 * n ^ 2) by exact_mod_cast free_count_bound n)
  rw [Real.log_pow] at hlog
  apply (div_le_iff₀ (by positivity)).2
  push_cast at hlog
  linarith

private theorem packing_lower_bound {T : ℕ → ℕ}
    (hT : ∀ k n : ℕ, 0 < k → T k ^ ((n / k) ^ 2) ≤ T n)
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (1 - (k : ℝ) / (n : ℝ)) ^ 2 * (Real.log (T k : ℝ) / (4 * (k : ℝ) ^ 2)) ≤
      Real.log (T n : ℝ) / (4 * (n : ℝ) ^ 2) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hdiv : (n : ℝ) - (k : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) := by
    have heq : ((n % k : ℕ) : ℝ) + (k : ℝ) * ((n / k : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n k
    have hrem : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt n hk
    linarith
  have hratio : 1 - (k : ℝ) / (n : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) := by
    rw [← div_self hnR.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hdiv hnR.le
  have hratio_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnR).2 hknR)
  have hlog : ((n / k : ℕ) : ℝ) ^ 2 * Real.log (T k : ℝ) ≤ Real.log (T n : ℝ) := by
    by_cases hzero : T k = 0
    · simpa [hzero] using Real.log_natCast_nonneg (T n)
    have hpos : 0 < (T k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have h := Real.log_le_log (pow_pos hpos _)
      (show (T k : ℝ) ^ ((n / k) ^ 2) ≤ (T n : ℝ) by exact_mod_cast hT k n hk)
    rw [Real.log_pow] at h
    exact_mod_cast h
  calc
    _ ≤ (((n / k : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) ^ 2 *
        (Real.log (T k : ℝ) / (4 * (k : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio_nonneg hratio 2)
        (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
    _ = (((n / k : ℕ) : ℝ) ^ 2 * Real.log (T k : ℝ)) / (4 * (n : ℝ) ^ 2) := by
      field_simp [hkR.ne', hnR.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hlog (by positivity)

/-- Independent tilings of disjoint `2k` by `2k` blocks give a tiling of the larger square. -/
def H1 : Prop :=
  ∀ k n : ℕ, 0 < k → tilingCount false k ^ ((n / k) ^ 2) ≤ tilingCount false n

/-- The correction to the torus log count after subtracting its extensive term. -/
def H2 : Prop :=
  let s := sSup (Set.range fun n : ℕ => Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ) ^ 2))
  Tendsto (fun n : ℕ => Real.log (tilingCount true n : ℝ) - 4 * s * (n : ℝ) ^ 2)
    atTop (𝓝 (Real.log 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401670.main := by
  intro hpack htorus
  let f (n : ℕ) := Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ) ^ 2)
  let s := sSup (Set.range f)
  have hbdd : BddAbove (Set.range f) := ⟨Real.log 9, by
    rintro _ ⟨n, rfl⟩
    exact entropy_le n⟩
  have hf_le (n : ℕ) : f n ≤ s := le_csSup hbdd (Set.mem_range_self n)
  have hf_nonneg (n : ℕ) : 0 ≤ f n := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hs : 0 ≤ s := (hf_nonneg 0).trans (hf_le 0)
  refine ⟨s, ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      by_cases ha₀ : a < 0
      · exact Eventually.of_forall fun n => ha₀.trans_le (hf_nonneg n)
      obtain ⟨k, hak⟩ : ∃ k : ℕ, a < f k := by
        by_contra! h
        exact (not_le_of_gt ha) (csSup_le (Set.range_nonempty f) (by
          rintro _ ⟨k, rfl⟩
          exact h k))
      have hk : 0 < k := by
        by_contra! hk
        have hzero : k = 0 := Nat.eq_zero_of_le_zero hk
        exact ha₀ (by simpa [hzero, f] using hak)
      have hz : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht : Tendsto (fun n : ℕ => (1 - (k : ℝ) / (n : ℝ)) ^ 2 * f k) atTop (𝓝 (f k)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2).mul_const (f k)
      filter_upwards [ht.eventually_const_lt hak, eventually_ge_atTop k] with n hn hkn
      exact hn.trans_le (packing_lower_bound hpack hk hkn)
    · intro a ha
      exact Eventually.of_forall fun n => (hf_le n).trans_lt ha
  · change Tendsto (fun n : ℕ => Real.log (tilingCount true n : ℝ) - 4 * s * (n : ℝ) ^ 2)
      atTop (𝓝 (Real.log 2)) at htorus
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hpos : ∀ᶠ n in atTop, 0 < tilingCount true n := by
      filter_upwards [htorus.eventually_const_lt hlog2] with n hn
      by_contra! hz
      have heq : tilingCount true n = 0 := Nat.eq_zero_of_le_zero hz
      have hnonpos : Real.log (tilingCount true n : ℝ) - 4 * s * (n : ℝ) ^ 2 ≤ 0 := by
        rw [heq, Nat.cast_zero, Real.log_zero, zero_sub]
        exact neg_nonpos.mpr (by positivity)
      exact (not_le_of_gt hn) hnonpos
    have hexp := (Real.continuous_exp.continuousAt.tendsto.comp htorus).div_const (2 : ℝ)
    rw [Real.exp_log (by norm_num : 0 < (2 : ℝ)), div_self (by norm_num : (2 : ℝ) ≠ 0)] at hexp
    refine hexp.congr' ?_
    filter_upwards [hpos] with n hn
    change Real.exp (Real.log (tilingCount true n : ℝ) - 4 * s * (n : ℝ) ^ 2) / 2 = _
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hn), div_div, mul_comm (Real.exp _) 2]

end OMA.R_oeis_a401670_R1
