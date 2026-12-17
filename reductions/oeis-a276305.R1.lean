import OMAStatements.S_oeis_a276305

-- Reduction oeis-a276305.R1 of A276305: Primes p such that d(p*(2p+1)) = 12 where d(n) is the number of divisors of n (A000005).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A276305 collects the primes p with d(p*(2p+1)) = 12.  Since p and 2p+1 are coprime and
-- d(p) = 2, membership asks for d(2p+1) = 6.  The reduction fixes the shape 2p+1 = 3^2 * q
-- with q a prime different from 3, which gives d(2p+1) = 3 * 2 = 6.  So every prime p with
-- 2p+1 = 9q, q prime, lies in the sequence, and the infinitude of the sequence follows from
-- the infinitude of the Dickson pair (q, (9q-1)/2) -- both prime -- which is H1.
-- H2 is the divisor count for that shape.  `main` does the index change: it discards the two
-- exceptional values q = 2 (no integral p) and q = 3 (where 2p+1 = 27 is a cube and d = 4),
-- checks that q |-> (9q-1)/2 is injective on the remaining odd primes, and transports
-- infinitude along that injection.

namespace OMA.R_oeis_a276305_R1

private def Dickson : Set ℕ := {q : ℕ | q.Prime ∧ ((9 * q - 1) / 2).Prime}

def H1 : Prop := Dickson.Infinite

def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → q ≠ 3 → 2 * p + 1 = 9 * q →
    (Nat.divisors (p * (2 * p + 1))).card = 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276305.main := by
  intro h1 h2
  have hinf : (Dickson \ {2, 3}).Infinite := h1.sdiff (Set.toFinite _)
  have hodd : ∀ q ∈ Dickson \ {2, 3}, q % 2 = 1 := by
    rintro q ⟨⟨hq, -⟩, hq23⟩
    have hq2 : q ≠ 2 := fun h => hq23 (by simp [h])
    exact Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hinj : Set.InjOn (fun q => (9 * q - 1) / 2) (Dickson \ {2, 3}) := by
    intro x hx y hy hxy
    have hx' := hodd x hx
    have hy' := hodd y hy
    simp only at hxy
    omega
  have hsub : (fun q => (9 * q - 1) / 2) '' (Dickson \ {2, 3}) ⊆ OMA.S_oeis_a276305.S := by
    rintro p ⟨q, hq, rfl⟩
    obtain ⟨⟨hqp, hpp⟩, hq23⟩ := hq
    have hq3 : q ≠ 3 := fun h => hq23 (by simp [h])
    have hqodd := hodd q ⟨⟨hqp, hpp⟩, hq23⟩
    have hkey : 2 * ((9 * q - 1) / 2) + 1 = 9 * q := by omega
    exact ⟨hpp, h2 _ q hpp hqp hq3 hkey⟩
  exact Set.Infinite.mono hsub (hinf.image hinj)

end OMA.R_oeis_a276305_R1
