import OMAStatements.S_mo_53609

namespace OMA.R_mo_53609_R1

open OMA.S_mo_53609

-- The geometric input comes from the asymptotic flats of Peterzil and Starchenko,
-- Algebraic and o-minimal flows on complex and real tori, https://arxiv.org/abs/1701.09080.

/-- A strip certificate records an integer normal, an integer lower level,
and a positive integer whose reciprocal is the margin from each level.
Covering a polynomial zero set by a given finite list of strips is
a real closed field sentence, as is validity of the coefficient codes. -/
def H1 : Prop :=
  REPred fun input : SystemCode =>
    ValidSystem input ∧ ∃ strips : List (List ℤ × ℤ × ℕ),
      ∀ x : Fin input.1 → ℝ, (∀ poly ∈ input.2, evaluate poly x = 0) →
        ∃ s ∈ strips, 0 < s.2.2 ∧
          (s.2.1 : ℝ) + (s.2.2 : ℝ)⁻¹ ≤
            (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ∧
          (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ≤
            (s.2.1 : ℝ) + 1 - (s.2.2 : ℝ)⁻¹

/-- The asymptotic-flat argument gives a finite strip cover whenever the
zero set has uniform positive distance from the lattice. -/
def H2 : Prop :=
  ∀ input : SystemCode, ValidSystem input → SeparatedFromLattice input →
    ∃ strips : List (List ℤ × ℤ × ℕ),
      ∀ x : Fin input.1 → ℝ, (∀ poly ∈ input.2, evaluate poly x = 0) →
        ∃ s ∈ strips, 0 < s.2.2 ∧
          (s.2.1 : ℝ) + (s.2.2 : ℝ)⁻¹ ≤
            (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ∧
          (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ≤
            (s.2.1 : ℝ) + 1 - (s.2.2 : ℝ)⁻¹

/-- Recognize invalid codes or failure of separation. For valid codes the
certificate search runs over the rational normal lattices of asymptotic flats,
including the zero-dimensional flats given by actual points. -/
def H3 : Prop :=
  REPred fun input : SystemCode => ¬ (ValidSystem input ∧ SeparatedFromLattice input)

lemma separation_of_strip_cover {input : SystemCode} {strips : List (List ℤ × ℤ × ℕ)}
    (cover : ∀ x : Fin input.1 → ℝ, (∀ poly ∈ input.2, evaluate poly x = 0) →
      ∃ s ∈ strips, 0 < s.2.2 ∧
        (s.2.1 : ℝ) + (s.2.2 : ℝ)⁻¹ ≤
          (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ∧
        (∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i) ≤
          (s.2.1 : ℝ) + 1 - (s.2.2 : ℝ)⁻¹) :
    SeparatedFromLattice input := by
  classical
  let normalSize (s : List ℤ × ℤ × ℕ) : ℝ :=
    ∑ i : Fin input.1, |(s.1[i.val]?.getD 0 : ℝ)|
  let cost (s : List ℤ × ℤ × ℕ) : ℝ := (s.2.2 : ℝ) * normalSize s
  have hcost_nonneg (s : List ℤ × ℤ × ℕ) : 0 ≤ cost s := by
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let total : ℝ := ∑ s ∈ strips.toFinset, cost s
  have htotal : 0 ≤ total := Finset.sum_nonneg fun s _ => hcost_nonneg s
  let epsilon := (total + 1)⁻¹
  have hdenom : 0 < total + 1 := by linarith only [htotal]
  have hEpsilon : 0 < epsilon := inv_pos.mpr hdenom
  refine ⟨epsilon, hEpsilon, ?_⟩
  intro x hx z
  obtain ⟨s, hs, hd, hleft, hright⟩ := cover x hx
  have hd0 : 0 < (s.2.2 : ℝ) := by exact_mod_cast hd
  by_contra! hdist
  have hcoord (i : Fin input.1) : |x i - (z i : ℝ)| ≤ epsilon := by
    have hsingle : (x i - (z i : ℝ)) ^ 2 ≤ ∑ j : Fin input.1, (x j - (z j : ℝ)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - (z j : ℝ))) (Finset.mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) hEpsilon.le).mp (by
      rw [sq_abs]
      exact (hsingle.trans hdist.le))
  let integerValue : ℤ := ∑ i : Fin input.1, s.1[i.val]?.getD 0 * z i
  let realValue : ℝ := ∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * x i
  have hgap : (s.2.2 : ℝ)⁻¹ ≤ |realValue - (integerValue : ℝ)| := by
    have cases : integerValue ≤ s.2.1 ∨ s.2.1 + 1 ≤ integerValue := by omega
    rcases cases with hlo | hhi
    · have h : (integerValue : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast hlo
      change (s.2.1 : ℝ) + (s.2.2 : ℝ)⁻¹ ≤ realValue at hleft
      exact (by linarith only [hleft, h] : (s.2.2 : ℝ)⁻¹ ≤ realValue - (integerValue : ℝ)).trans
        (le_abs_self _)
    · have h : (s.2.1 : ℝ) + 1 ≤ (integerValue : ℝ) := by exact_mod_cast hhi
      change realValue ≤ (s.2.1 : ℝ) + 1 - (s.2.2 : ℝ)⁻¹ at hright
      exact (by linarith only [hright, h] :
        (s.2.2 : ℝ)⁻¹ ≤ -(realValue - (integerValue : ℝ))).trans (neg_le_abs _)
  have hdiff : realValue - (integerValue : ℝ) =
      ∑ i : Fin input.1, (s.1[i.val]?.getD 0 : ℝ) * (x i - (z i : ℝ)) := by
    simp only [realValue, integerValue, Int.cast_sum, Int.cast_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have habs : |realValue - (integerValue : ℝ)| ≤ normalSize s * epsilon := calc
    _ ≤ ∑ i : Fin input.1, |(s.1[i.val]?.getD 0 : ℝ) * (x i - (z i : ℝ))| := by
      rw [hdiff]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin input.1, |(s.1[i.val]?.getD 0 : ℝ)| * epsilon :=
      Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    _ = _ := by simp only [normalSize, Finset.sum_mul]
  have hcost : cost s ≤ total :=
    Finset.single_le_sum (fun t _ => hcost_nonneg t) (List.mem_toFinset.mpr hs)
  have hstrict : total * epsilon < 1 := by
    change total * (total + 1)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one hdenom).2 (lt_add_of_pos_right _ zero_lt_one)
  have hsmall : (s.2.2 : ℝ) * |realValue - (integerValue : ℝ)| < 1 := calc
    _ ≤ (s.2.2 : ℝ) * (normalSize s * epsilon) := mul_le_mul_of_nonneg_left habs hd0.le
    _ = cost s * epsilon := by simp only [cost, mul_assoc]
    _ ≤ total * epsilon := mul_le_mul_of_nonneg_right hcost hEpsilon.le
    _ < 1 := hstrict
  have hlarge := mul_le_mul_of_nonneg_left hgap hd0.le
  rw [mul_inv_cancel₀ hd0.ne'] at hlarge
  exact (not_lt_of_ge hlarge) hsmall

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_53609.main := by
  intro hCoverRE hCoverExists hNegative
  have hPositive : REPred fun input : SystemCode => ValidSystem input ∧ SeparatedFromLattice input :=
    REPred.of_eq hCoverRE fun input => by
      constructor
      · rintro ⟨hvalid, strips, hcover⟩
        exact ⟨hvalid, separation_of_strip_cover hcover⟩
      · rintro ⟨hvalid, hsep⟩
        exact ⟨hvalid, hCoverExists input hvalid hsep⟩
  have hDecidable := ComputablePred.computable_iff_re_compl_re'.2 ⟨hPositive, hNegative⟩
  obtain ⟨decider, hCompute, hCorrect⟩ := ComputablePred.computable_iff.1 hDecidable
  refine ⟨decider, hCompute, fun input hvalid => ?_⟩
  have h : ValidSystem input ∧ SeparatedFromLattice input ↔ decider input = true :=
    Iff.of_eq (congrFun hCorrect input)
  exact h.symm.trans (and_iff_right hvalid)

end OMA.R_mo_53609_R1
