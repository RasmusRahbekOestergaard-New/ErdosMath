# Young's theorems

Not an Erdős problem. Lean proofs of results named after Young that are not in Mathlib.

## 1. Young's convolution inequality (done)

For `1 ≤ p, q, r ≤ ∞` with `1/p + 1/q = 1/r + 1`,

    ‖f ⋆ g‖_r ≤ ‖f‖_p ‖g‖_q.

- [`Young/Convolution.lean`](Young/Convolution.lean): the statement for scalar-valued functions on
  any locally compact, second countable group with a Haar measure
  (`Young.eLpNorm_convolution_le`), and the discrete form on a countable discrete group with
  counting measure, such as `ℤ` or `ZMod q`, where the convolution is `∑ y, f y * g (x - y)`
  (`Young.eLpNorm_convolution_count_le`). It also proves that counting measure on such a group is
  a Haar measure, which Mathlib does not state.
- [`Young/Carleson/`](Young/Carleson): the proof, copied from the
  [Carleson project](https://github.com/fpvandoorn/carleson) (Apache 2.0, © its authors),
  `Carleson/ToMathlib/MeasureTheory/Integral/MeanInequalities.lean` and the nine `ToMathlib` files
  it imports, at commit `3778cdb`. The only change is the module prefix
  (`Carleson.ToMathlib.` → `Young.Carleson.`). Those files also contain the version for a general
  bilinear map `L` (`ENNReal.eLpNorm_convolution_le_enorm_mul`) and for periodic functions on an
  interval (`ENNReal.eLpNorm_Ioc_convolution_le_enorm_mul`).

`lake build` checks everything; [`Audit.lean`](Audit.lean) prints the axioms of the main theorems
(only `propext`, `Classical.choice`, `Quot.sound`). This folder pins the same Lean and Mathlib as
the Carleson project (Lean v4.36.0-rc1), newer than the other folders here.

## 2. Matthew Young's hybrid large sieve (in progress: stages 1 and 2 done)

M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith.
(2024), doi 10.4064/aa230213-1-1, arXiv 2208.03358. Its Theorem 1.1 is the hybrid bound used by
the 158/156 bounded gap manuscripts (see [Bounded gaps research](../BoundedGapsResearch)):

    ∫_{T/2 ≤ |t| ≤ T} Σ*_{Q/2 < q ≤ Q, (q,k)=1} Σ_{θ mod k} |Σ_{N/2 < ab ≤ N, (a,b)=1} α_{a,b} (χθ)(a) (χθ)‾(b) (a/b)^{it}|² dt
        ≪_ε (QkTN)^ε (Q²kT + N) ‖α‖²,

χ primitive mod q. Not formalised anywhere as far as we know. It will live in its own folder on
the [Elliott–Halberstam](../ElliottHalberstam) toolchain, whose classical large sieve (additive
and primitive-character forms) is the starting point. Stages:

1. **Statement and trivial bound (done).**
   - [`Hybrid/Discrete.lean`](Young/Hybrid/Discrete.lean): the large sieve for the family χθ
     (χ primitive mod q ≤ Q with (q, k) = 1, θ any character mod k), with Q²k rather than (Qk)²:
     `largeSieve_family`, ≤ (4N + 5Q²k + 4)‖a‖². Built on the classical large sieve of
     [Elliott–Halberstam](../ElliottHalberstam), which this folder now imports.
   - [`Hybrid/Gaussian.lean`](Young/Hybrid/Gaussian.lean): a Gaussian form of Gallagher's lemma,
     ∫ e^{−πt²/T²}|∑ d_n e^{itλ_n}|² dt = (T²/π) ∫ |∑ d_n e^{−a(x−λ_n)²}|² dx (`kernel_identity`),
     which avoids Plancherel for step functions.
   - [`Hybrid/HybridSieve.lean`](Young/Hybrid/HybridSieve.lean): the hybrid large sieve for the
     family, ∫_{−T}^{T} ∑ |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt ≤ 3100 (1 + log T)(Q²kT + N)‖c‖²
     (`hybridLargeSieve`).
   - [`Hybrid/Statement.lean`](Young/Hybrid/Statement.lean): Young's norm (1.3) and the
     statements of Theorems 1.1, 1.5 and 1.6 (`Theorem11`, `Theorem15`, `Theorem16`). The maxima
     Δ' and Δ̄ are phrased as hypotheses `Δ' ≤ D`, so no suprema are needed. The arXiv text prints
     the t-range of (1.3) two ways; we use T/2 ≤ |t| ≤ T.
   - [`Hybrid/Trivial.lean`](Young/Hybrid/Trivial.lean): the trivial bound (1.5),
     Δ ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N) (`trivial_bound`).
2. **The bootstrap (Section 2) (done).** `theorem11_of_theorem15_theorem16`: Theorems 1.5 and 1.6
   imply Theorem 1.1, with no other hypotheses.
   - [`Hybrid/Norm.lean`](Young/Hybrid/Norm.lean): Δ as an infimum and the absorption step
     Δ ≤ Δ/2 + E ⇒ Δ ≤ 2E.
   - [`Hybrid/MonoN.lean`](Young/Hybrid/MonoN.lean): Lemma 2.1, monotonicity in N
     (`youngBound_of_mul_prime`).
   - [`Hybrid/Characters.lean`](Young/Hybrid/Characters.lean): χψ is primitive mod qp for χ, ψ
     primitive to coprime moduli, and determines χ (not in Mathlib).
   - [`Hybrid/Duality.lean`](Young/Hybrid/Duality.lean): the primal form (1.3) and the dual
     form (1.4) have the same norm.
   - [`Hybrid/MonoQ.lean`](Young/Hybrid/MonoQ.lean): Lemma 2.2, monotonicity in Q
     (`youngBound_of_mul_prime_Q`), by Young's dual argument. One primitive ψ mod p per prime
     is enough.
   - [`Hybrid/PrimeBlock.lean`](Young/Hybrid/PrimeBlock.lean),
     [`Hybrid/Iterate.lean`](Young/Hybrid/Iterate.lean), [`Hybrid/Push.lean`](Young/Hybrid/Push.lean):
     primes in (P, 8P] from Mathlib's Chebyshev bounds; iterating Lemmas 2.1 and 2.2 to push N
     or Q up by a factor Y ≤ X⁴ at the cost of a constant and a window K X^{4η}.
   - [`Hybrid/Bootstrap.lean`](Young/Hybrid/Bootstrap.lean): H1(e), H2(e), Lemmas 2.3 and 2.4,
     H2(2) from the trivial bound, and the iteration e ↦ 2 − 1/e down to Theorem 1.1.
   - [`Hybrid/Props.lean`](Young/Hybrid/Props.lean): Propositions 2.5 and 2.6.
   - Every file above is stated for a selection Θ of the characters θ mod k (`allΘ`: Young's
     (1.3); `primΘ`: primitive θ only, his (5.7)). `theorem11_of_theta` runs the bootstrap on
     Δ_Θ.
   - [`Hybrid/Divisor.lean`](Young/Hybrid/Divisor.lean): the divisor bound τ(n) ≪_ε n^ε (not in
     Mathlib).
   - [`Hybrid/Reduction.lean`](Young/Hybrid/Reduction.lean): Δ(Q, k, T, N) ≤ ∑_{j ∣ k}
     Δ_prim(Q, j, T, N), so H1/H2 bounds for Δ_prim transfer to Δ, and Theorems 1.5 and 1.6 for
     primitive θ (the form Section 5 proves) give Theorem 1.1 (`theorem11_of_prim`).
3. **Theorem 1.6** (family-average side, Section 5): character orthogonality, divisor switching,
   Mellin inversion and a contour shift.
   - [`Hybrid/Delta2.lean`](Young/Hybrid/Delta2.lean): Young's Δ₂ (5.8), summing over primitive
     ψ mod qk for all Q/2 < q ≤ Q, and Δ_prim ≤ Δ₂ (`youngBound_prim_of_two`), from the injective
     map (χ, θ) ↦ χθ.
   - [`Hybrid/Lemma54.lean`](Young/Hybrid/Lemma54.lean): Lemma 5.4, removing (a₁b₁, a₂b₂) = 1 from
     the bilinear form by Möbius inversion (`lemma54`, and `lemma54'` with the divisor bound).
     One Möbius variable e ∣ (a₁b₁, a₂b₂) suffices (Young uses four).
   - [`Hybrid/Orthogonality.lean`](Young/Hybrid/Orthogonality.lean): the first steps of
     Proposition 5.5. Orthogonality of all characters mod m for natural arguments, the expansion
     of ∑_ψ |∑ α λ_ψ|² into pairs with a₁b₂ ≡ a₂b₁ (mod m), and the diagonal: on coprime pairs
     a₁b₂ = a₂b₁ forces (a₁, b₁) = (a₂, b₂), so the diagonal is φ(m) ∑_{(ab,m)=1} |α|².
   - [`Hybrid/SmoothWeight.lean`](Young/Hybrid/SmoothWeight.lean): Young's smooth weight w (from a
     Mathlib bump function) and his smooth sum S with weights w(|t|/T) w(q/Q) qk/φ(qk);
     Δ₂ ≤ S (`youngBound2_of_smooth`).
   - [`Hybrid/CharDecomp.lean`](Young/Hybrid/CharDecomp.lean): for coprime levels every character
     mod qp is χψ for a unique pair (`prodChar_bijective`), so character sums split.
   - [`Hybrid/ConductorSplit.lean`](Young/Hybrid/ConductorSplit.lean): q = r_k q′ (k-smooth part
     times k-coprime part), Young's size cond_{q′}(ψ)·r_k of ψ mod qk (equal to q for primitive
     ψ), and the conductor split S ≤ S_∞ − S_{≤Y} for Y ≤ Q/4 (`smoothSum_le_sub`).
   - [`Hybrid/GcdParam.lean`](Young/Hybrid/GcdParam.lean): blueprint Lemma A, gcd(a₁b₂, a₂b₁) =
     (a₁, a₂)(b₁, b₂) for coprime pairs (`gcd_mul_cross`), and the key Möbius identity
     ∑_{d∣g} μ(d) ∑_{r∣D, r∣g^∞} [dr ∣ D] G(dr) = G(1) (`sum_moebius_smooth_eq`) that replaces
     Young's four-way split (5.39) in the main-term cancellation.
   - [`Hybrid/SmoothCount.lean`](Young/Hybrid/SmoothCount.lean): #{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε by
     Rankin's trick and Mathlib's Euler products (`card_smooth_le_rpow`).
   - [`Hybrid/ShiftT.lean`](Young/Hybrid/ShiftT.lean): Lemma T. Translating t moves into the
     coefficients, so Δ(Q, k, T, N) ≤ 4(T/T′) Δ(Q, k, T′, N) for 0 < T′ ≤ T
     (`youngBound_shift_T`).
   - [`Hybrid/Lemma54Two.lean`](Young/Hybrid/Lemma54Two.lean): Lemma 5.4 with sides of different
     sizes M₁, M₂ (`lemma54_two`), as the blueprint needs for a₁′b₁′ and a₂′b₂′.
   - [`Hybrid/SInfty.lean`](Young/Hybrid/SInfty.lean): the exact, finite steps of S_∞ (blueprint
     Prop. 5.5, Steps 1–4). Orthogonality turns S_∞ into a sum over pairs x, y and moduli q, where
     the weight qk/φ(qk) cancels φ(qk) (`smoothSumInf_eq`). Its terms are weighted by
     W(L) = ∫ w(|t|/T) e^{itL} dt (`wHat`). The diagonal a₁b₂ = a₂b₁ gives at most
     16B²Q²kT‖α‖² when w ≤ B, which is (5.26) (`smoothSumInf_diag_le`). By sign symmetry the rest is
     2 Re O₊ (`sum_sInfTerm_eq`). For one pair with a₁b₂ > a₂b₁, the congruence mod qk reduces to
     (q, g) = 1 and qk ∣ D = m₁ − m₂ (`orthCond_iff`). Möbius detection and the switch q = D/(kr)
     turn the q-sum into ∑_{d∣g} μ(d) ∑_{r : dkr ∣ D} (`sum_moduliW_orthCond`, `sum_offPlus_eq`).
   - [`Hybrid/CharDetect.lean`](Young/Hybrid/CharDetect.lean): character detection and the
     primitive reduction (Prop. 5.5, Step 6). Lifting is a bijection from primitive characters at
     the divisors of k onto all characters mod k (`sum_char_eq_sum_primitive`), so the congruence
     m₁ ≡ m₂ (mod r) is detected through primitive characters (`sum_primitive_mul_conj`). For
     r₁ = q′t, with s₁ the q′-smooth part of t and s₂ the rest, φ(q′t) = φ(q′)s₁φ(s₂)
     (`totient_split`), and χ(m) = χ*(m)·1[(m, s₂) = 1] (`liftChar_apply_eq`).
   - [`Hybrid/ZSeries.lean`](Young/Hybrid/ZSeries.lean): Lemma 5.1 (blueprint stage 4). The
     series Z_{c,d}(s) = ∑_{m∣c^∞} ∑_{(n,cd)=1} (n/φ(n)) (mn)^{-s} equals ζ(s)P(s)ν_c(s)δ_d(s) for
     Re s > 1, with P(s) = ∏_p (1 + p^{-s}/(p−1)) (`zSeries_hasSum`). The right side is holomorphic
     on Re s > 0 except at s = 1 (`differentiableAt_zCont`), with residue P(1)ν_c(1)δ_d(1)
     (`tendsto_zCont_residue`), and P(1) = ζ(2)ζ(3)/ζ(6) (`eProd_one`). On the strip,
     ζ(s) = 1/(s−1) + 1 − s∫_1^∞ {t} t^{-s-1} dt (`riemannZeta_eq_zetaTail`), which gives
     |Z| ≪_ε (1/|s−1| + 1 + |s|) c^ε d^ε on Re s ≥ ε (`norm_zCont_le`).
   - [`Hybrid/Separation.lean`](Young/Hybrid/Separation.lean): Lemma 5.2′ (blueprint stage 5).
     In the coordinates x = log(m₂/M), ζ = (log(m₁/m₂) − log(1 + R/16))/min(R, 1), R = V/M, the
     weight v(m₂/M) ω₀((m₁−m₂)/V) ((m₁−m₂)/V)^{s−1} is a fixed-box smooth function (`fSep_ptSep`)
     whose derivatives up to order 4 are ≪ (1 + |s|)⁴ uniformly in M, V (`exists_bound_fSep`).
     Fourier inversion on ℂ ≅ ℝ² then separates it, with (1 + ‖w‖)⁴ |𝓕f(w)| ≤ C (1 + |s|)⁴
     (`separation`).
   - [`Hybrid/ContourShift.lean`](Young/Hybrid/ContourShift.lean): blueprint stage 6. If f = G + c/(s − s₀)
     with G holomorphic on the strip a ≤ Re s ≤ b, f integrable on both edges and f → 0 uniformly
     as |Im s| → ∞, then ∫_(b) f − ∫_(a) f = 2πc (`contour_shift`).
   - [`Hybrid/MellinShift.lean`](Young/Hybrid/MellinShift.lean): the Mellin step of Prop 5.3 (stage 7).
     w̃(σ + it) ≪ (1 + |t|)⁻³ by three integrations by parts (`norm_mellinW_le`); Mellin inversion and
     the sum–integral swap on Re s = 2; then the contour shift gives
     Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + iy) X^{ε+iy} Z(ε + iy) dy (`mellin_shift`), specialised to
     Z_{c,d} of Lemma 5.1 in `mellin_shift_zCont`.
   - [`Hybrid/Prop53Chars.lean`](Young/Hybrid/Prop53Chars.lean): the characters of S≤Y (Prop 5.3). Each
     ψ mod qk is θχ* with θ mod r_k k and χ* primitive mod q′* ∣ q′, of size q′* r_k (`gcd_conductor_prodChar`,
     `sum_small_eq`); the θ-sum is orthogonality mod r_k k (`sum_theta_norm_sq`).
   - [`Hybrid/ModuliSeries.lean`](Young/Hybrid/ModuliSeries.lean): the moduli sum of S≤Y is a Z_{c,d} series
     (Prop 5.3). For q = r q′ with c = q′* ∣ q′ and (q′, g) = 1, Σ w(q/Q) q′/φ(q′) = (c/φ(c)) Σ_m zCoef_{c,kg}(m) w(m rc/Q)
     (`sum_moduli_eq_tsum`), which is the residue term plus the Re s = ε integral (`sum_moduli_eq_shift`).
   - [`Hybrid/Prop53Expand.lean`](Young/Hybrid/Prop53Expand.lean): S≤Y expanded over (q, χ*, x, y) (Prop 5.3,
     `smoothGP_small_eq`); the weight qk/φ(qk) and the θ-orthogonality factor φ(r_k k) combine to qk/φ(q′).
   - [`Hybrid/Prop53Regroup.lean`](Young/Hybrid/Prop53Regroup.lean): S≤Y regrouped by (χ*, r_k) (Prop 5.3,
     `smoothSumSmall_regroup`). The q-sum is `moduliSum`, which is the residue term plus the Re s = ε integral, or
     zero (`moduliSum_eq`).
   - [`Hybrid/DeltaSep.lean`](Young/Hybrid/DeltaSep.lean): the δ-factor of Z_{c,kg} separated in x and y by
     inclusion–exclusion on the common primes (`deltaFac_sep`), with the separating sum ≪ a^ε (`norm_sepSum_le`).
     This replaces the gcd parametrisation that the paper uses for the shifted integral of S≤Y.
   - [`Hybrid/Prop53Bound.lean`](Young/Hybrid/Prop53Bound.lean): polarized orthogonality (`sum_lam1_bilin`) and
     the bilinear family bound (`norm_family_le`): a separated (x, y)-form, summed over primitive χ of modulus
     in (R/2, R], is at most a sum of Δ-forms at heights T/2, T, 2T.
   - [`Hybrid/Prop53Sep.lean`](Young/Hybrid/Prop53Sep.lean): the shifted integrand separated into x- and
     y-coefficients (`charPart_delta_eq`), with the separated coefficients small on average (`sum_sepCoeff_le`).
   - [`Hybrid/Prop53Shift.lean`](Young/Hybrid/Prop53Shift.lean): S≤Y = residue term + shifted integral
     (`smoothSumSmall_split`); the shifted integral as one y-integral (`smallShift_eq`) with a separated
     integrand (`shiftH_eq`).
   - [`Hybrid/Prop53Final.lean`](Young/Hybrid/Prop53Final.lean): **the shifted integral S′≤Y is acceptable**
     (`norm_smallShift_le`): |S′≤Y| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖² given Δ ≤ D at the levels rk,
     r ≤ Y k-smooth, moduli up to 2Y/r and heights T/2, T, 2T.
   - [`Hybrid/WHatDecay.lean`](Young/Hybrid/WHatDecay.lean): rapid decay of the t-weight,
     |W_T(L)| |L|^n ≪_n T^{1−n} (`norm_wHat_mul_pow_le`), for the truncation step of S_∞.
   - [`Hybrid/SInftyTrunc.lean`](Young/Hybrid/SInftyTrunc.lean): truncation of S_∞: pairs with
     |log(m₁/m₂)| > Λ contribute ≪ K T^{1−n} Λ^{−n} N ‖α‖² (`norm_sum_far_le`).
   - [`Hybrid/SInftyGcd.lean`](Young/Hybrid/SInftyGcd.lean): the gcds (a₁, a₂), (b₁, b₂) fixed by
     separable Möbius inversion (`sum_moebius_gcd_eq`, `sum_pairs_gcd_eq`).
   - [`Hybrid/SInftyDetect.lean`](Young/Hybrid/SInftyDetect.lean): exact character detection
     1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ Σ_χ χ(m₁) χ̄(m₂) for coprime m₁ > m₂ (`dvd_sub_detect`), and O₊ with the
     gcds freed and the divisibility dkr ∣ D detected by characters (`sum_offPlus_detect`).
   - [`Hybrid/SInftyDual.lean`](Young/Hybrid/SInftyDual.lean): the dual weight w♯(t) = w(1/(2t))/t²,
     again admissible, with w(a/n)·a/n² = w♯(n/(2a))/(4a) (`w_div_mul_eq_dual`).
   - [`Hybrid/SInftyPrim.lean`](Young/Hybrid/SInftyPrim.lean): the detected r-sum after the
     primitive reduction, as Z_{c,KM} series with the dual weight (`sum_r_prim_eq`), and its Mellin
     shift (`tsum_dual_eq`), whose residue term does not depend on D.
   - [`Hybrid/DyadicPartition.lean`](Young/Hybrid/DyadicPartition.lean): a smooth dyadic partition
     of unity ω₀ with tsupport in [1/2, 2] (`sum_omega0_eq_one`).
   - [`Hybrid/SInftySplit.lean`](Young/Hybrid/SInftySplit.lean): the r-sum of one pair split dyadically
     in D, with the conductor restriction r₀c ≤ 8V/(kQ) imposed before the Mellin shift (`sum_r_split`).
   - [`Hybrid/SInftyMainShift.lean`](Young/Hybrid/SInftyMainShift.lean): O₊ = residue part + shifted
     part, after the Möbius expansion of the gcds (`sum_offPlus_main_shift`).
   - [`Hybrid/MellinDecay.lean`](Young/Hybrid/MellinDecay.lean): |w̃(σ+it)|(1+|t|)^n ≪_n 1 on
     ε ≤ σ ≤ 2, by n integrations by parts (`norm_mellinW_le_pow`).
   - [`Hybrid/SInftyLine.lean`](Young/Hybrid/SInftyLine.lean): the shifted part of O₊ as one line
     integral (1/2π)∫Φ(y)H_∞(y)dy with H_∞ a finite sum (`shiftTotal_eq`).
   - [`Hybrid/SInftyReduce.lean`](Young/Hybrid/SInftyReduce.lean): H_∞ in reduced pairs
     u, v ∈ pairs(N/(g₁g₂)), where m₁ = u₁v₂ and m₂ = v₁u₂ are the cross terms of u, v (`hTot_eq_reduced`).
   - [`Hybrid/SInftySep.lean`](Young/Hybrid/SInftySep.lean): the separation kernel in the dyadic
     ranges m₂ ~ M, m₁ − m₂ ~ V (`kernel_eq_fSep`), and the Fourier phase split into a u-part and a
     v-part (`fourierChar_inner_ptSep`).
   - **Shifted S_∞ term (Prop. 5.5)**: near and far dyadic pieces, the bound
     for one piece, dyadic boxes (`smoothSum_le_boxes`), the bilinear form of
     the residual part (`exists_bilin_restInf_le`), and the total bound for the
     shifted term (`exists_shiftTotal_le`), conditional on a Δ′-type bound.
   - **Main term, first steps**: both residue main terms written as pair sums
     (`smallPart_main_eq`, `mainInf_eq`) and their symmetry (`aSmall_swap`).
   - **Main term of `S_∞ − S_{≤Y}`** (`MainKey`, `MainReduce`, `MainFar`, `MainDiag`, `MainDBil`,
     `MainGlue`, `MainOm`, `MainAssembly`): the off-diagonal difference split into far, diagonal,
     `D` and `Ω` pieces, each bounded (`exists_far_main_le`, `exists_main_diag_le`,
     `exists_D_total_le`, `exists_Om_total_le`).
   - **Theorem 1.6, assembled** (`Thm16Prelim`, `Thm16Main`, `Thm16Shift`, `Thm16Box`,
     `Thm16Smooth`, `Thm16Final`): the bound for one dyadic box (`exists_box_le`), the sum over
     boxes with the parameter choices (`exists_smooth_core`), and
     `theorem16''_prim : Theorem16'' primΘ`, proved. The `ε`-window of `Δ̄'` is `(QkTN)^ε`
     (`DeltaPrimeWin`). Hence `theorem11_of_theorem15' : Theorem15' primΘ → Theorem11`.
4. **Theorem 1.5** (functional-equation side, Section 4): the functional equation of Dirichlet
   L-functions (in Mathlib), Stirling-type bounds for the gamma factors, Mellin inversion and two
   contour shifts. The largest stage. **In progress.** Done so far (all axiom-clean):
   - Per-pair functional equation and the split of a pair kernel into main term, polar terms,
     shifted-line terms and tail (`FEPair`, `DualTail`, `PairSplit`, `Tail`: `pairKernel_split'`).
   - Separation of variables and the bilinear bounds for families of pairs (`SepCore`, `SepPair`,
     `SepLine`, `SepE2`, `E1Fam`, `E2Fam`: `e1_family_bound`, `e2_family_bound`, also for pairs
     whose moduli share primes).
   - The S-layer: side sieves under phases and shifts (`SidePhase`), the dual bound from a side
     sieve on `dyadic T` (`DualLimit`: `dualBound_of_sideSieve`), `S ≤ S_∞ − S_{≤Y}` (`SInf`,
     `STrunc`: `trunc_le`), and the elementary main term matched with the pair main terms
     (`SElem`: `elemMain_eq`, `bilForm_mainPair`).
   - Lemma 4.11 glue: all pairs of characters bounded through the outer tuples and the
     configuration kernels, which need only agree on primitive pairs (`PairAvgBound`, `Glue411`,
     `GlueSum`: `pairs_bound_total`).
   - Remaining: the per-pair kernels and the configuration bound (Möbius for `(a, b) = 1`, side
     sieves from `Δ'`), the tail and diagonal terms, parity, and the final assembly of
     `Theorem15' primΘ`.
