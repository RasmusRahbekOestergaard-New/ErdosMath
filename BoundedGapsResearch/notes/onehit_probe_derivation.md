# The one-hit criterion with an n-dependent multiplier, in the Maynard–Tao limit

Working notes, 14 December 2026. This derives the integrals used by
[`scripts/onehit_probe.py`](../scripts/onehit_probe.py) and
[`scripts/onehit_probe_multi.py`](../scripts/onehit_probe_multi.py). It is a model computation, not a
proof of anything about primes. The starting point is the "probes" chapter of the 158 manuscript
(Glazer / GPT-6.3 Astra, commit 83f91d4); the formulas below were re-derived and agree with its
equations for the one- and two-insertion responses in the uncapped case.

## 1. Setting

- k positions n + h_1, …, n + h_k, after a W-trick. Lengths are measured in units of log R with
  R = x^{θ/2}; θ is the level of distribution assumed for the primes (for all moduli).
- A sieve sum is A(F; n) = Σ_{d_i | n+h_i} Π_i μ(d_i) · F̄(t_1, …, t_k), t_i = log d_i / log R, where
  F̄ is the k-fold tail integral of the "y-function" F. Maynard's two facts, with a common
  normalisation:
  - integers: mean of A(F)A(G) → ∫ F G dt (the diagonal pairing);
  - primes at position i: mean of 1_prime(n+h_i) A(F)A(G) → (θ/2) ∫ (∫F dt_i)(∫G dt_i).
- We use trial functions of the total only: F(t) = f(t_1+…+t_k), f supported on [0, c_F];
  U likewise on [0, c_U]. Budget: c_U ≤ 1 and c_F + c_U ≤ 2, so every prime-side product FU or U²
  has modulus at most x^θ.
- Probe at position i with tail function β: L_i(n) = Σ_{d | n+h_i} μ(d) β(log d / log R). We take
  β(σ) = (1 − σ/ρ)_+ and L = Σ_i L_i. Budget on the integer side: L·F has length c_F + ρ in units
  of log R, and its square must have modulus below x, i.e. c_F + ρ < 1/θ (about 1.9 for θ = 0.525).

## 2. One position: the local computation

Fix a position and a prime p not dividing W, of size l = log p / log R. Write I = 1_{p | n+h_i} and
χ = (1 − pI)/(p − 1). In Laplace variables (a root function of the position's total ξ is a
superposition of e^{−sξ}), the two roots contribute factors 1 + e^{−sl}χ and 1 + e^{−tl}χ, and a
probe with multiplicative weight z(l) contributes 1 − z(l) I. Since P(I = 1) = 1/p,

    E[(1 + X_s χ)(1 + X_t χ)(1 − zI)] = 1 + (1/p)[ X_s X_t − (1 − X_s)(1 − X_t) z ] + O(p^{-2}).

The product over p of the X_s X_t part gives the background 1/(s+t) = 1/S after normalisation
(the diagonal pairing). By Mertens the rest gives

    exp( − ∫_0^∞ (1 − e^{−sl})(1 − e^{−tl}) z(l) dl/l ).                                   (2.1)

For β(σ) = e^{−uσ} the probe is Π_{p | m}(1 − e^{−u l_p}), so z = e^{−ul} and (2.1) equals

    κ_u(s,t) = u (S + u) / ((s + u)(t + u)) = u/(s+u) + u/(t+u) − u²/((s+u)(t+u)).

Inverting, with every factor e^{−ua} read as β(a) (linearity in β):

    κ_β = −β'(ξ) dξ ⊗ δ_0(η)  −  δ_0(ξ) ⊗ β'(η) dη  −  β''(ξ + η) dξ dη       on the quadrant ξ, η ≥ 0,

where β'' is the second derivative on σ > 0 including the atoms at interior kinks. The site measure
is Δ ∗ κ_β, Δ = ∫ δ_{(l,l)} dl being the diagonal. For the linear β:

    κ = (1/ρ) [ Leb on {(τ, 0)} + Leb on {(0, τ)} − Leb on {(τ, ρ − τ)} ],   0 ≤ τ ≤ ρ,      (2.2)

of total mass 1. (Equivalently the site measure has density (1/2ρ)[1_{|x−y|<ρ} + 1_{x+y<ρ}]: a
probe smears the diagonal pairing over a strip of width ρ.)

Two probes at the same position, with β_1 = e^{−uσ}, β_2 = e^{−vσ}: the product of the probes has
z = e^{−ul} + e^{−vl} − e^{−(u+v)l}, so (2.1) gives κ_u κ_v / κ_w with w = u + v, and

    1/κ_w = 1 + st / (w (w + S)),     1/(w(w+S)) = ∫_0^∞ e^{−wr} ∫_0^r e^{−Sz} dz dr.

Since e^{−ur} κ_u is κ of the shifted function β^r(σ) = β(σ + r), the same-position measure is

    Δ ∗ [ κ_{β1} ∗ κ_{β2}  +  ∫_0^∞ dr ∫_0^r dz  ∂_x ∂_y ( δ_{(z,z)} ∗ κ_{β1^r} ∗ κ_{β2^r} ) ].      (2.3)

For linear β, κ_{β^r} is (2.2) with τ ≤ ρ − r and the same prefactor 1/ρ (its mass is β(r)).
Probes at two different positions simply give the product of the two site measures.

## 3. Assembly for functions of the total

For f, g functions of the total, the k − m positions without a probe contribute Δ^{∗(k−m)}, and all
that matters is the push-forward to the two totals. Define, with the common factor 1/(k−1)! dropped,

    Φ(ξ, η)  = ∫_0^∞ l^{k−1} f(l + ξ) g(l + η) dl,
    Ψ_r(ξ, η) = ∫_0^∞ [W(m) − W((m − r)_+)] f'(m + ξ) g'(m + η) dm,     W(m) = m^k / k.

(Ψ_r is ∫_0^r dz of the Φ built from f', g' and shifted by (z,z); the mixed derivative in (2.3) falls
on f and g because the measure has no mass on the axes when k ≥ 2 and f, g are continuous.) Then

    G0(f,g) = <F, G>       = ∫ l^{k−1} f g dl,
    G1(f,g) = <F, L G>     = k ∫ Φ dκ,
    G2(f,g) = <L F, L G>   = k² ∫ Φ d(κ∗κ)  +  k ∫_0^ρ dr ∫ Ψ_r d(κ^r ∗ κ^r),                    (3.1)

and for two different probe lengths the same with κ_a ∗ κ_b and r ≤ min(ρ_a, ρ_b). The k² term
collects k(k−1) pairs of different positions and the first half of the k same-position terms.
Prime side: J(f,g) = k(k−1) ∫ s^{k−2} f̃(s) g̃(s) ds with f̃(s) = ∫_s^∞ f.

All integrands are polynomials on pieces bounded by the lines ξ − η = c_F − c_G, ξ = c_F, η = c_G,
so Gauss–Legendre on clipped polygons is exact up to rounding.

## 4. The criterion as an optimisation

With H = 2FU − U² and w = (F, U, LF, LU), a quadratic form D = wᵀPw satisfies D ≥ 0 and D ≥ H at
every n if P ⪰ 0 and P − K_τ ⪰ 0 for some τ, where

    wᵀ K_τ w = 2FU − U² + 2τ (F·LU − U·LF) = H.

The τ-term vanishes identically on actual values; it is what makes an n-dependent multiplier useful.
(With one quadratic relation the S-lemma makes this condition also necessary.) For a fixed trial the
least integer-side cost is explicit: min tr(PΓ) = sum of the positive eigenvalues of K_τ Γ, Γ the
4×4 Gram matrix of w, minimised over τ. The model value is

    M = sup_{f, u, τ}  [2J(f,u) − J(u,u)] / (sum of positive eigenvalues of K_τ Γ(f,u)),

and the criterion reads (θ/2) M > 1. Restricting w to (F, U) gives the constant-multiplier class,
which is the standard signed minorant up to the substitution W = αF + βU; in a finite basis it is
slightly larger than D = F², so **gains are measured against the constant-multiplier value M0c**.
With m probes w has 2(m+1) entries and there is one τ for each pair of multipliers.

## 5. Checks made

1. ρ → 0: G1/k → G0 and G2/k² → G0 (error O(ρ²)); the gain over M0c tends to 0 (139 millionths at
   ρ = 0.01, k = 36).
2. Positivity: the Gram matrix of {F_i, U_j, LF_i, LU_j} is positive definite in every case tried
   (k = 2, 6, 36; ρ from 0.01 to 0.8). Without the derivative term of (2.3) it is **not** (negative
   eigenvalues), so that term's presence and sign are pinned down.
3. Quadrature orders: raising all Gauss orders changes the forms by less than 1e-13.
4. Actual integers, k = 1 ([`scripts/probe_validate.py`](../scripts/probe_validate.py),
   [`data/probe_validate_k1.txt`](../data/probe_validate_k1.txt)): windows of 2·10^7 integers at
   x = 10^8 … 10^18. At x = 10^18 measured/predicted is 0.95–0.96 for G0, 1.006–1.008 for G1 and
   0.986–0.990 for G2, approaching 1 with corrections of order 1/log x.
5. Actual integers, k = 2, positions n and n + 2 with n ≡ 11 mod 30
   ([`scripts/probe_validate_k2.py`](../scripts/probe_validate_k2.py),
   [`data/probe_validate_k2.txt`](../data/probe_validate_k2.txt)): the four quantities (no probe, one
   probe, probes at two positions, two probes at one position) all converge at the same rate and
   extrapolate linearly in 1/log x to 0.94–0.97 of the prediction. This is consistent, but the
   resolution is only about 3%.

Not checked: the assembly for k > 2 beyond positivity; the passage from the fragment-capped harmonic
measure of the manuscripts to the uncapped Lebesgue limit used here (the manuscripts cap prime
factors at x^0.148; this model has no cap).
