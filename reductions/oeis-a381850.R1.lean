import OMAStatements.S_oeis_a381850

-- Reduction oeis-a381850.R1 of A381850: Primes p preceded and followed by primes whose difference is less than 2*log(p).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381850_R1

open Filter OMA.S_oeis_a381850
open scoped Classical Topology

/-- The preceding prime lies within the logarithmic threshold. -/
def H1 : Prop :=
  let shortLeft (p : ℕ) : Prop := p.Prime ∧ 1 ≤ Nat.count Nat.Prime p ∧
    (p : ℝ) - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ) < 2 * Real.log (p : ℝ)
  Tendsto (fun x : ℕ => (Nat.count shortLeft (x + 1) : ℝ) / (Nat.primeCounting x : ℝ))
    atTop (𝓝 (1 - 1 / Real.exp 1 ^ 2))

/-- The preceding prime is in range, but the full span to the next prime is too large. -/
def H2 : Prop :=
  let shortLeft (p : ℕ) : Prop := p.Prime ∧ 1 ≤ Nat.count Nat.Prime p ∧
    (p : ℝ) - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ) < 2 * Real.log (p : ℝ)
  Tendsto (fun x : ℕ => (Nat.count (fun p => shortLeft p ∧ ¬ P p) (x + 1) : ℝ) /
    (Nat.primeCounting x : ℝ))
    atTop (𝓝 (2 / Real.exp 1 ^ 2))

private theorem shortLeft_of_good {p : ℕ} (hp : P p) : p.Prime ∧ 1 ≤ Nat.count Nat.Prime p ∧
    (p : ℝ) - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ) < 2 * Real.log (p : ℝ) := by
  have hnext : (p : ℝ) ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) : ℝ) := by
    exact_mod_cast (calc
      p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := (Nat.nth_count hp.1).symm
      _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ _))
  exact ⟨hp.1, hp.2.1, (sub_le_sub_right hnext _).trans_lt hp.2.2⟩

private theorem partition_count (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (hqp : ∀ n, q n → p n) (x : ℕ) :
    Nat.count p x = Nat.count q x + Nat.count (fun n => p n ∧ ¬ q n) x := by
  induction x with
  | zero => simp
  | succ x ih =>
      simp only [Nat.count_succ, ih]
      by_cases hq : q x
      · simp [hqp x hq, hq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      · by_cases hp : p x <;> simp [hp, hq, Nat.add_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381850.main := by
  intro hleft hone
  unfold H1 at hleft
  unfold H2 at hone
  let shortLeft (p : ℕ) : Prop := p.Prime ∧ 1 ≤ Nat.count Nat.Prime p ∧
    (p : ℝ) - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ) < 2 * Real.log (p : ℝ)
  have hratio : Tendsto (fun x : ℕ => (Nat.count P (x + 1) : ℝ) / (Nat.primeCounting x : ℝ))
      atTop (𝓝 (1 - 3 / Real.exp 1 ^ 2)) := by
    have hsub := hleft.sub hone
    have hlim : (1 - 1 / Real.exp 1 ^ 2) - 2 / Real.exp 1 ^ 2 = 1 - 3 / Real.exp 1 ^ 2 := by ring
    rw [hlim] at hsub
    refine hsub.congr' (Eventually.of_forall fun x => ?_)
    change (Nat.count shortLeft (x + 1) : ℝ) / (Nat.primeCounting x : ℝ) -
      (Nat.count (fun n => shortLeft n ∧ ¬ P n) (x + 1) : ℝ) / (Nat.primeCounting x : ℝ) =
      (Nat.count P (x + 1) : ℝ) / (Nat.primeCounting x : ℝ)
    have hcount : (Nat.count shortLeft (x + 1) : ℝ) =
        (Nat.count P (x + 1) : ℝ) + (Nat.count (fun n => shortLeft n ∧ ¬ P n) (x + 1) : ℝ) := by
      exact_mod_cast partition_count shortLeft P (fun n => shortLeft_of_good (p := n)) (x + 1)
    rw [← sub_div]
    congr 1
    exact sub_eq_iff_eq_add.mpr hcount
  have hpositive : 0 < 1 - 3 / Real.exp 1 ^ 2 := by
    apply sub_pos.mpr ((div_lt_one (by positivity)).2 ?_)
    nlinarith [Real.exp_one_gt_two, sq_nonneg (Real.exp 1 - 2)]
  have hinfinite : (Set.ofPred P).Infinite := by
    by_contra h
    have hfinite : (Set.ofPred P).Finite := Set.not_infinite.mp h
    have hprime : Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
    have hzero : Tendsto (fun x : ℕ => (hfinite.toFinset.card : ℝ) / (Nat.primeCounting x : ℝ))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hprime.inv_tendsto_atTop.const_mul (hfinite.toFinset.card : ℝ)
    have hnonpos := le_of_tendsto_of_tendsto' hratio hzero fun x =>
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfinite (x + 1))
        (Nat.cast_nonneg _)
    exact (not_le_of_gt hpositive) hnonpos
  have ha : Tendsto a atTop atTop :=
    (Nat.nth_strictMono hinfinite).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (hratio.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change (Nat.count P (a n + 1) : ℝ) / (Nat.primeCounting (a n) : ℝ) = _
  rw [a, Nat.count_succ P, Nat.count_nth_of_infinite hinfinite,
    if_pos (Nat.nth_mem_of_infinite hinfinite _), Nat.sub_add_cancel hn]

end OMA.R_oeis_a381850_R1
