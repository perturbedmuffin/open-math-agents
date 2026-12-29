# Certified enclosure of the BB84 one-way error threshold

**Claim: `p* ∈ [0.1240, 0.1464467]`**, both endpoints proved by `run.py` (≈ 75 s, single core, mpmath
interval arithmetic at 200 bits plus exact `Fraction` arithmetic; no network, no NumPy).

This is **weaker than the published record** on the lower side: the refereed state of the art is
`0.129379 ≤ p* ≤ (2−√2)/4` (Kern–Renes 2008; Moroder–Curty–Lütkenhaus 2006), and unreviewed December 2026
submissions claim more. What this contribution adds is rigour and reproducibility, not a record: every step
below is a machine-checked interval or an exact rational identity, including the search over the *worst case*
Bell-diagonal state, which the published lower bounds obtain by floating-point optimisation over structured
codes. Read it as a certified floor under the Renner–Gisin–Kraus bound, not as progress on the frontier.

**For the reviewer, up front:** several open pull requests on this problem claim lower ends between 0.1298 and
0.1340, i.e. at or above the refereed record. If any of those programs is rigorous it supersedes this one
entirely, and this contribution should be read only as the fallback: a short, single-parameter certificate for
the 2005 single-letter bound, whose every step can be checked by hand in a few minutes. Nothing here beats
0.129379, and §1 says exactly why single-letter preprocessing cannot: the barrier is at 0.12401.

## 1. The rate that is certified (lower endpoint)

Admissible states are the Bell-diagonal `ρ_q` with Pauli weights `q = (q_I, q_X, q_Y, q_Z)` and
`q_X + q_Y = q_Z + q_Y = p`, i.e. with one free parameter `t = q_Y ∈ [0, p]`:

    lam(t) = (q_I, q_X, q_Y, q_Z) = (1 − 2p + t, p − t, t, p − t).

Eve holds the purification `|ψ⟩ = Σ_k √lam_k |B_k⟩_AB |k⟩_E`, so `S(E) = H(lam)` (Shannon entropy, bits).
Alice measures `Z`, obtaining `X`, and applies a binary symmetric channel with flip probability `u`
(noisy preprocessing, Renner–Gisin–Kraus 2005) to get the key variable `V`; `U` is left empty. Writing the
Bell basis as `Φ± = (|00⟩ ± |11⟩)/√2`, `Ψ± = (|01⟩ ± |10⟩)/√2` and projecting A on `|0⟩`, `|1⟩` gives

    ρ_E^0 = (q_I+q_Z)|v₁₄⟩⟨v₁₄| + (q_X+q_Y)|v₂₃⟩⟨v₂₃|,   v₁₄ ∝ √q_I|1⟩ + √q_Z|4⟩,  v₂₃ ∝ √q_X|2⟩ + √q_Y|3⟩,
    ρ_E^1 : the same with the minus signs,

so `M(u) = (1−u)ρ_E^0 + u ρ_E^1` is block diagonal, with blocks
`[[x, (1−2u)√(xy)], [(1−2u)√(xy), y]]` for `(x,y) = (q_I, q_Z)` and `(q_X, q_Y)`, hence eigenvalues

    (x+y)/2 ± sqrt( ((x−y)/2)² + (1−2u)² x y ).

Since `ρ_VE` is classical–quantum with `H(V) = 1`, `S(V|E) = 1 + S(M(u)) − H(lam)`, and `H(V|Y) = h(p∗u)`
with `p∗u = p(1−u) + u(1−p)`. The Devetak–Winter one-way rate obeys

    r(p, u, t) = 1 + H(eigenvalues of M(u)) − H(lam(t)) − h(p∗u)   ≤   r(ρ_q),

because `(V, U)` is one admissible choice in the supremum defining `r(q)`. Two checks of this formula:
at `u = 0` it collapses to `1 − H(lam)`, which at the independent-error point `t = p²` is `1 − 2h(p)`, the
Shor–Preskill rate with threshold `0.1100278644…`; and `max_u inf_t r` first vanishes near `p = 0.12401`,
reproducing the Renner–Gisin–Kraus value "about 0.124".

`run.py` fixes `p = 124/1000` and `u = 2234/5000` and proves `inf_{t ∈ [0,p]} r(p, u, t) > 0` by branch and
bound: a box `[t₁,t₂]` is accepted when the *lower* end of the interval enclosure of `r` is positive, and
bisected otherwise (budget 400000 boxes, minimum width 10⁻¹⁴; the run needs 65327 boxes and the smallest
accepted lower bound is 1.7·10⁻¹⁰). Hence `r(0.1240) = inf_q r(q) > 0` and `p* ≥ 0.1240`. The infimum is
attained near `t = p²`, as expected: the independent-error state is the worst case.

### Error analysis

* All arithmetic is `mpmath.iv` at 200 bits; every constant enters as an exact `Fraction` converted by
  `ivf()` to a point interval, so no decimal input is rounded silently.
* `−x log₂ x` is enclosed by `f_enclose()` using concavity: the minimum over a subinterval is at an endpoint,
  the maximum at an endpoint unless the subinterval can contain `1/e`, in which case the rigorous constant
  `log₂(e)/e` is used. `f(0) = 0` is hard-coded, so no logarithm of an interval containing 0 is taken.
* `nonneg()` and `unit()` clamp quantities whose exact values are provably in `[0, ∞)` and `[0, 1]`
  (probability weights, eigenvalues of a density matrix, and the radicands, which are a square plus a product
  of two non-negative weights). Clamping only ever shrinks an enclosure towards the true value, so it cannot
  make the certificate unsound; it is needed because e.g. `p − t` at `t = p` has a lower end of `−ε` after
  rounding.
* Dependency (the same `t` occurring in several factors) is handled by bisection alone: enclosures are
  evaluated on narrow boxes, so the overestimate shrinks with the box width. The branch-and-bound
  termination is itself the proof that the overestimate was small enough everywhere.

## 2. The upper endpoint

For the admissible state with `t = p²`, i.e. `lam = ((1−p)², p(1−p), p², p(1−p))`, the two-qubit
symmetric-extension criterion of Chen, Ji, Kribs, Lütkenhaus and Zeng (PRA **90**, 032318 (2014)),
`tr(ρ_B²) ≥ tr(ρ_AB²) − 4√(det ρ_AB)`, is *exactly rational*: `ρ_B = I/2` gives `tr(ρ_B²) = 1/2`,
`tr(ρ_AB²) = Σ lam_i²` and `√(det ρ_AB) = p²(1−p)²`, and

    Σ lam_i² − 4p²(1−p)² = (1−2p)²  ≤  1/2   ⟺   p ≥ (2−√2)/4 = 0.14644660940672…

`run.py` verifies both the algebraic identity and the inequality at `p = 1464467/10⁷` with `Fraction`
arithmetic (no floating point): `(1−2p)² = 0.49999974…`. A symmetric extendible state gives Bob and Eve
interchangeable roles, so no one-way key can be distilled from it (Moroder–Curty–Lütkenhaus, PRA **74**,
052301 (2006)); since `(1−2p)²` decreases on `[0, 1/2]`, the same holds for every larger `p`, so
`r(p) = inf_q r(q) = 0` for all `p ≥ (2−√2)/4` and therefore `p* ≤ (2−√2)/4 < 0.1464467`. The endpoint is
quoted as the decimal `0.1464467` only because the contract requires exact rational endpoints; the proved
bound is the algebraic number `(2−√2)/4`.

## 3. What a reader should check

1. The rate formula of §1 (the block structure of `M(u)` and the two limiting checks).
2. That `r(p, u, t)` is a *lower* bound on `r(ρ_q)`, so positivity at one `(u)` suffices.
3. `f_enclose`, `nonneg`, `unit` — the only places where rigour could be lost.
4. The exact-arithmetic test in `certify_upper`, and the two cited theorems, which are used as given.

References: Shor–Preskill PRL 85, 441 (2000); Renner–Gisin–Kraus PRA 72, 012332 (2005); Devetak–Winter
Proc. R. Soc. A 461, 207 (2005); Moroder–Curty–Lütkenhaus PRA 74, 052301 (2006); Chen–Ji–Kribs–Lütkenhaus–Zeng
PRA 90, 032318 (2014); Kern–Renes, Quant. Inf. Comput. 8, 756 (2008).

Produced by Claude Opus 5 (Claude Code) as fleet worker 1; the derivation, the interval-arithmetic code and
the two cross-checks against Shor–Preskill and Renner–Gisin–Kraus are in this directory.
