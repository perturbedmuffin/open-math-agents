import OMAStatements.S_oeis_a033451

-- Reduction oeis-a033451.R1 of A033451: Initial prime in set of 4 consecutive primes with common difference 6.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a033451_R1

/-- Choose a residue class that obstructs every off-grid offset by a factor
of the modulus, while leaving all the grid offsets coprime to the modulus.
One can assign a distinct prime larger than the offset range to each off-grid
offset and combine the resulting congruences by the Chinese remainder theorem. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ m a : ℕ, 0 < m ∧
    (∀ q : ℕ, q.Prime → q ∣ m → k * k.factorial < q) ∧
    (∀ i < k, Nat.Coprime (a + i * k.factorial) m) ∧
    ∀ r < k * k.factorial, ¬ k.factorial ∣ r → ¬ Nat.Coprime (a + r) m

/-- Simultaneous primality for the common-slope linear forms with factorial
spacing. This is a restricted form of Dickson's conjecture. For a prime
dividing the slope, the coprimality assumption gives local admissibility.
For any other prime at most k, the factorial makes all offsets equal
modulo that prime. Each prime greater than k has more than k residues. -/
def H2 : Prop :=
  ∀ k m a : ℕ, 0 < m →
    (∀ q : ℕ, q.Prime → q ∣ m → k * k.factorial < q) →
    (∀ i < k, Nat.Coprime (a + i * k.factorial) m) →
    ∃ t : ℕ, 0 < t ∧ ∀ i < k, (a + m * t + i * k.factorial).Prime

private theorem next_prime_eq {n p q : ℕ} (hn : Nat.nth Nat.Prime n = p)
    (hpq : p < q) (hq : q.Prime)
    (gap : ∀ x, p < x → x < q → ¬ x.Prime) :
    Nat.nth Nat.Prime (n + 1) = q := by
  have hlt : p < Nat.nth Nat.Prime (n + 1) := by
    rw [← hn]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  apply le_antisymm
  · by_contra! h
    have hle := Nat.le_nth_of_lt_nth_succ h hq
    omega
  · by_contra! h
    exact gap _ hlt h (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)

private theorem prime_block {k b d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (prime : ∀ i < k, (b + i * d).Prime)
    (gap : ∀ i, i + 1 < k → ∀ x, b + i * d < x → x < b + (i + 1) * d → ¬ x.Prime) :
    ∃ n : ℕ, ∀ i < k, Nat.nth Nat.Prime (n + i) = Nat.nth Nat.Prime n + i * d := by
  let n := Nat.count Nat.Prime b
  have hb : b.Prime := by simpa using prime 0 hk
  have hn : Nat.nth Nat.Prime n = b := Nat.nth_count hb
  have hblock (i : ℕ) (hi : i < k) : Nat.nth Nat.Prime (n + i) = b + i * d := by
    induction i with
    | zero => simpa using hn
    | succ i ih =>
      rw [Nat.add_succ]
      apply next_prime_eq (ih (by omega)) _ (prime (i + 1) hi) (gap i hi)
      rw [Nat.succ_mul]
      omega
  exact ⟨n, fun i hi => by rw [hn, hblock i hi]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033451.main := by
  intro hresidues hsimultaneous k
  by_cases hk : 0 < k
  · let d := k.factorial
    have hd : 0 < d := Nat.factorial_pos k
    obtain ⟨m, a, hm, hlarge, hcoprime, hcover⟩ := hresidues k
    obtain ⟨t, ht, hprime⟩ := hsimultaneous k m a hm hlarge hcoprime
    obtain ⟨n, hn⟩ := prime_block hk hd hprime (by
      intro i hi x hxLeft hxRight hxPrime
      let r := x - (a + m * t)
      have hx : a + m * t + r = x := by omega
      have hleft : i * d < r := by omega
      have hright : r < (i + 1) * d := by omega
      have hbound : r < k * d :=
        hright.trans_le (Nat.mul_le_mul_right d (Nat.le_of_lt hi))
      have hnotOnGrid : ¬ d ∣ r := by
        rintro ⟨j, hj⟩
        rw [hj, Nat.mul_comm d j] at hleft hright
        have h₁ := Nat.lt_of_mul_lt_mul_right hleft
        have h₂ := Nat.lt_of_mul_lt_mul_right hright
        omega
      have hmx : m < x := by
        have hmt : m ≤ m * t := Nat.le_mul_of_pos_right _ ht
        omega
      apply hcover r hbound hnotOnGrid
      apply (Nat.coprime_add_mul_left_left (a + r) m t).mp
      have heq : a + r + m * t = x := by omega
      rw [heq, hxPrime.coprime_iff_not_dvd]
      exact fun hdiv => (Nat.not_le_of_lt hmx) (Nat.le_of_dvd hm hdiv))
    exact ⟨n, d, hn⟩
  · exact ⟨0, 0, fun i hi => by omega⟩

end OMA.R_oeis_a033451_R1
