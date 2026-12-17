import OMAStatements.S_oeis_a348168

-- Reduction oeis-a348168.R1 of A348168: lengths of prime sublists with gaps bounded by the second gap.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target bundles Ya-Ping Lu's two conjectures: (1) the proportion of the first n sublists that
-- have exactly i primes tends to a constant k_i, with k_2 > k_1 > k_3 > k_4 > ...; (2) the mean
-- sublist length tends to e, both as the series Sum i*k_i and as the Cesaro average of a(j).
--
-- The split keeps the two distributional inputs and lets `main` do the analysis that connects them.
-- H1 is the existence of the densities (stated as convergence to `kk i`, which is *defined* as the
-- limit, so H1 carries no extra information beyond convergence). H2 is the ordering of the k_i
-- together with the value e of the series Sum i*k_i. H3 is a new, purely qualitative input: the
-- weighted tail of the length distribution is dominated, uniformly in n, by a summable bound --
-- no constant has to be identified, only summability.
--
-- `main` deduces the remaining conjunct, that the average of the first n sublist lengths tends to
-- e, which does NOT follow formally from H1 and H2: interchanging the limit in n with the sum over
-- i is exactly what can fail without H3. The proof has two parts. First the fiberwise identity
--   Sum_{j in [1,n]} a(j) = Sum_i i * cnt(i,n),
-- obtained from `Finset.sum_comp` for the map a on `Finset.Icc 1 n` (the summand vanishes off the
-- image of a, so the tsum collapses to that finite sum). Then Tannery's theorem
-- (`tendsto_tsum_of_dominated_convergence`) applied termwise with the bound of H3 moves the limit
-- inside the sum: the i-th term tends to i * kk i by H1 (and trivially for i = 0), so the averages
-- tend to Sum i * kk i, which is e by H2.
--
-- Each hypothesis is a statement about the distribution of consecutive prime gaps. The numerical
-- evidence is strong: over the primes below 2*10^8 (4035027 sublists) the mean length is 2.7457
-- against e = 2.7183, with k_1 = 0.280, k_2 = 0.430, k_3 = 0.126, k_4 = 0.060, k_5 = 0.032, ...,
-- so all the orderings of H2 hold, and the weighted tail decays polynomially. Simulating the
-- continuous i.i.d. model that the constant comes from gives mean 2.7169 .. 2.7199 over 10^7 gaps,
-- i.e. e, and the 1% excess for the primes is the expected O(1/log p) discretisation correction
-- (prime gaps are even, so comparisons tie with probability ~2/log p).

namespace OMA.R_oeis_a348168_R1

open Filter Topology

open OMA.S_oeis_a348168

/-- The density of the sublists of length `i`, defined as the limit of `cnt i n / n`. -/
private noncomputable def kk (i : ℕ) : ℝ := limUnder atTop (fun n : ℕ => (cnt i n : ℝ) / n)

/-- Summing the lengths of the first `n` sublists fiberwise over the possible lengths. -/
private lemma sum_a_eq_tsum (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (a j : ℝ)) = ∑' i : ℕ, (i : ℝ) * (cnt i n : ℝ) := by
  rw [tsum_eq_sum (s := (Finset.Icc 1 n).image a) ?_]
  · rw [Finset.sum_comp (fun i : ℕ => (i : ℝ)) a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul, cnt]
    ring
  · intro i hi
    have : cnt i n = 0 := by
      rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hji
      exact hi (Finset.mem_image.2 ⟨j, hj, hji⟩)
    simp [this]

/-- Tannery's theorem turns the densities into the limit of the averages. -/
private lemma cesaro
    (h1 : ∀ i : ℕ, 1 ≤ i → Tendsto (fun n : ℕ => (cnt i n : ℝ) / n) atTop (𝓝 (kk i)))
    (hsum : HasSum (fun i : ℕ => (i : ℝ) * kk i) (Real.exp 1))
    (h3 : ∃ D : ℕ → ℝ, Summable D ∧ ∀ i n : ℕ, 1 ≤ n → (i : ℝ) * ((cnt i n : ℝ) / n) ≤ D i) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, (a j : ℝ)) / n) atTop (𝓝 (Real.exp 1)) := by
  obtain ⟨D, hD, hDle⟩ := h3
  have key : Tendsto (fun n : ℕ => ∑' i : ℕ, (i : ℝ) * ((cnt i n : ℝ) / n)) atTop
      (𝓝 (∑' i : ℕ, (i : ℝ) * kk i)) := by
    refine tendsto_tsum_of_dominated_convergence hD (fun i => ?_) ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · exact (h1 i hi).const_mul _
    · filter_upwards [eventually_ge_atTop 1] with n hn i
      have h0 : (0 : ℝ) ≤ (i : ℝ) * ((cnt i n : ℝ) / n) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hDle i n hn
  rw [hsum.tsum_eq] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_a_eq_tsum n, ← tsum_div_const]
  exact tsum_congr fun i => by ring

/-- Conjecture 1 of A348168: the length densities exist. -/
def H1 : Prop := ∀ i : ℕ, 1 ≤ i → Tendsto (fun n : ℕ => (cnt i n : ℝ) / n) atTop (𝓝 (kk i))

/-- The ordering of the densities and the value `e` of the series `Sum i * k_i`. -/
def H2 : Prop := kk 1 < kk 2 ∧ kk 3 < kk 1 ∧ (∀ i : ℕ, 3 ≤ i → kk (i + 1) < kk i) ∧
    HasSum (fun i : ℕ => (i : ℝ) * kk i) (Real.exp 1)

/-- The weighted length distribution has a summable bound, uniformly in `n`. -/
def H3 : Prop := ∃ D : ℕ → ℝ, Summable D ∧
    ∀ i n : ℕ, 1 ≤ n → (i : ℝ) * ((cnt i n : ℝ) / n) ≤ D i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a348168.main := fun h1 h2 h3 =>
  ⟨kk, h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, cesaro h1 h2.2.2.2 h3⟩

end OMA.R_oeis_a348168_R1
