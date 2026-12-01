import OMAStatements.S_oeis_a338578

-- Reduction oeis-a338578.R1 of A338578: Primes p such that (r-p)*(r-q) > r, where q and r are the next two primes.
-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a338578_R1

/-- The square of an individual gap stays a fixed fraction below its upper prime. -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n ≥ N,
    let q := Nat.nth Nat.Prime (n + 1)
    let r := Nat.nth Nat.Prime (n + 2)
    m * ((r - q) * (r - q)) + r ≤ m * r

/-- The product of adjacent gaps, divided by the upper prime, tends to zero. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n ≥ N,
    let p := Nat.nth Nat.Prime n
    let q := Nat.nth Nat.Prime (n + 1)
    let r := Nat.nth Nat.Prime (n + 2)
    m * ((q - p) * (r - q)) ≤ r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338578.main := by
  intro hsingle hadjacent
  obtain ⟨m, hm, N, hsingle⟩ := hsingle
  obtain ⟨M, hadjacent⟩ := hadjacent m hm
  refine (Set.finite_lt_nat (max N M)).subset ?_
  intro n hn
  change n < max N M
  by_contra! hnLarge
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n + 1)
  let r := Nat.nth Nat.Prime (n + 2)
  change r < (r - p) * (r - q) at hn
  have hq : p ≤ q := Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hr : q ≤ r := Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hsplit : r - p = (r - q) + (q - p) := by omega
  have hs : m * ((r - q) * (r - q)) + r ≤ m * r :=
    hsingle n ((le_max_left N M).trans hnLarge)
  have ha : m * ((q - p) * (r - q)) ≤ r :=
    hadjacent n ((le_max_right N M).trans hnLarge)
  apply hn.not_ge
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [hsplit, add_mul, mul_add]
  exact (Nat.add_le_add_left ha _).trans hs

end OMA.R_oeis_a338578_R1
