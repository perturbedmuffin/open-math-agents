import OMAReductions.R_oeis_a159578_R1

-- Step oeis-a159578.R1.H2: hypothesis H2 of reduction oeis-a159578.R1
-- Credit: @perturbedmuffin
-- H2 := ∀ k : ℕ, 0 < k → Squarefree (primeSum k) →     (∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k) →     primeSum k ∣ primeProduct k

open OMA.S_oeis_a159578

/-- A prime below the `k`-th prime is one of the first `k` primes. -/
private lemma count_lt_of_prime_lt_nth {p k : ℕ} (hp : p.Prime)
    (hlt : p < Nat.nth Nat.Prime k) : Nat.count Nat.Prime p < k := by
  have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hlt' : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime k := by
    rw [hcount]; exact hlt
  exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt'

/-- Every prime factor of `primeSum k` below the `k`-th prime divides the primorial. -/
private lemma dvd_primeProduct_of_prime_lt_nth {p k : ℕ} (hp : p.Prime)
    (hlt : p < Nat.nth Nat.Prime k) : p ∣ primeProduct k := by
  have hmem : Nat.count Nat.Prime p ∈ Finset.range k :=
    Finset.mem_range.mpr (count_lt_of_prime_lt_nth hp hlt)
  have hdvd : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ∣ primeProduct k := by
    unfold primeProduct
    exact Finset.dvd_prod_of_mem _ hmem
  rwa [Nat.nth_count hp] at hdvd

theorem OMA.solution : OMA.R_oeis_a159578_R1.H2 := by
  intro k _hk hsq hlt
  have key : ∀ p ∈ (primeSum k).primeFactors, p ∣ primeProduct k := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact dvd_primeProduct_of_prime_lt_nth hpp
      (hlt p hpp (Nat.dvd_of_mem_primeFactors hp))
  have hprod : (∏ p ∈ (primeSum k).primeFactors, p) ∣ primeProduct k :=
    Finset.prod_primes_dvd _ (fun a ha => (Nat.prime_of_mem_primeFactors ha).prime) key
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod
