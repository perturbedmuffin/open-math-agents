import OMAStatements.S_oeis_a322293

-- Reduction oeis-a322293.R1 of A322293: integers k such that A322292(k) <= k (Erdős problem 385).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- `k ∈ S` says that every composite `m < k` satisfies `m + lpf(m) ≤ k`, i.e. that no interval
-- `(m, m + lpf(m)]` covers `k`. Erdős conjectured that only finitely many `k` escape.
--
-- `main` extracts everything the two smallest choices of `m` give, which cuts the problem down to
-- two thin classes:
--
-- * `m = k - 1` (the case `j = 1`): if `k - 1` is composite then `m + lpf(m) ≥ k + 1 > k`, so every
--   `k ≥ 3` in `S` has `k - 1` PRIME. In particular every odd `k ≥ 5` is excluded outright, since
--   then `k - 1` is even and larger than 2 — so `S` contains no odd number beyond 1 and 3.
-- * `m = k - 3` (the case `j = 3`): for even `k ≥ 7` in `S` with `k - 3` composite, the same
--   computation forces `lpf(k - 3) ≤ 3`, and `k - 3` is odd, so `lpf(k - 3) = 3` and hence `3 ∣ k`.
--
-- Therefore `S ⊆ {k < 7} ∪ {k ∈ S : k - 3 is prime} ∪ {k ∈ S : 3 ∣ k}`, and the two hypotheses are
-- the finiteness of those two classes. Both are strictly smaller problems: H1 only concerns `k`
-- whose two predecessors `k - 1` and `k - 3` are both prime (a twin-prime pair `k - 3 < k - 1`
-- once `k ≡ 2 mod 6`), and H2 only concerns multiples of 3. Members of `S` are sparse for the
-- expected sieve reason — for `k ∈ S` every `k - j` with `j` odd must be prime or have a prime
-- factor at most `j`, while the integers just below `k` free of prime factors `≤ j` have density
-- about `e^{-γ}/log j` — so neither class is in doubt numerically; what is missing is a proof.

namespace OMA.R_oeis_a322293_R1

open OMA.S_oeis_a322293

/-- `j = 1`: if `k - 1` is composite it covers `k`, so every `k ≥ 3` in `S` has `k - 1` prime. -/
private lemma prime_pred_of_mem {k : ℕ} (hk : k ∈ S) (h3 : 3 ≤ k) : Nat.Prime (k - 1) := by
  by_contra hnp
  have h1 : k - 1 < k := by omega
  have h2 : 1 < k - 1 := by omega
  have := hk.2 (k - 1) h1 h2 hnp
  have hmf : 2 ≤ (k - 1).minFac := (Nat.minFac_prime (by omega)).two_le
  omega

/-- Odd `k ≥ 5` are not in `S`: `k - 1` would be an even prime larger than 2. -/
private lemma not_mem_of_odd {k : ℕ} (hodd : ¬ 2 ∣ k) (h5 : 5 ≤ k) : k ∉ S := by
  intro hk
  have hp := prime_pred_of_mem hk (by omega)
  have hd : 2 ∣ (k - 1) := by omega
  have := Nat.Prime.eq_one_or_self_of_dvd hp 2 hd
  omega

/-- `j = 3`: for even `k ≥ 7` in `S`, either `k - 3` is prime or `3 ∣ k`. -/
private lemma three_dvd_of_mem {k : ℕ} (hk : k ∈ S) (h7 : 7 ≤ k) (heven : 2 ∣ k)
    (hnp : ¬ Nat.Prime (k - 3)) : 3 ∣ k := by
  have h1 : k - 3 < k := by omega
  have h2 : 1 < k - 3 := by omega
  have hle := hk.2 (k - 3) h1 h2 hnp
  have hmf2 : 2 ≤ (k - 3).minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf3 : (k - 3).minFac ≤ 3 := by omega
  have hdvd : (k - 3).minFac ∣ (k - 3) := Nat.minFac_dvd _
  have hodd : ¬ 2 ∣ (k - 3) := by omega
  have hne2 : (k - 3).minFac ≠ 2 := by
    intro h2'
    rw [h2'] at hdvd
    exact hodd hdvd
  have hmf_eq : (k - 3).minFac = 3 := by omega
  have hdvd3 : (3 : ℕ) ∣ (k - 3) := by
    have h := hdvd
    rw [hmf_eq] at h
    exact h
  omega

/-- Only finitely many `k ∈ S` have `k - 3` prime. -/
def H1 : Prop := {k : ℕ | k ∈ S ∧ Nat.Prime (k - 3)}.Finite

/-- Only finitely many `k ∈ S` are divisible by 3. -/
def H2 : Prop := {k : ℕ | k ∈ S ∧ 3 ∣ k}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322293.main := by
  intro h1 h2
  have hsub : S ⊆ (Set.Iio 7) ∪
      ({k : ℕ | k ∈ S ∧ Nat.Prime (k - 3)} ∪ {k : ℕ | k ∈ S ∧ 3 ∣ k}) := by
    intro k hk
    rcases lt_or_ge k 7 with h | h
    · exact Or.inl h
    by_cases hp : Nat.Prime (k - 3)
    · exact Or.inr (Or.inl ⟨hk, hp⟩)
    by_cases he : 2 ∣ k
    · exact Or.inr (Or.inr ⟨hk, three_dvd_of_mem hk h he hp⟩)
    · exact absurd hk (not_mem_of_odd he (by omega))
  exact Set.Finite.subset ((Set.finite_Iio 7).union (h1.union h2)) hsub

end OMA.R_oeis_a322293_R1
