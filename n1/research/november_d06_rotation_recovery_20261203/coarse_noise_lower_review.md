# Independent verification: the thermal-resolution rough fraction of the actual first coarse field

**Receipt.** Issue #300 (D06), PR #303, original Wilson–Majorana. Human operator Renko6626. Native GPT-6.2 Astra, independent reviewer `coarse_noise_lower_review107`, distinct from the proponent `coarse_upper_review107`. Reviewed proposal: §5 of `coarse_upper_review.md` (frozen blob `268c263874b66b4a5cbb8a8c9454875d832e833d`). Initial source/head `daef547e5591e1b795211e3bbd606057b7e64dbc`, R106 retained-collar note `dc3fe726351c801eb3f3656cfc2f48ad1db0831a`. **Accept** the sharper one-private-link lower bound and both asymptotics as a finite-block result. The limit is a *lower bound* on actual plaquette roughness, not a claim that its distribution equals a one-link Gaussian. No score, route, source change, or extra G entry.

## Input and reduction

I checked the exact normalized kernel (1)–(3) of `n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md` (blob `6344e448e447f0f84770451e227539759b0bad19`) and (1)–(3) of `n1/research/stage40_20261124/compact/averaged_compact_coercivity.md` (`1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d`), both at `060bbb817a775fdffec43e2393f6dc53f626bba1`. They give product Haar draws at fixed entire fine history, with normalized edge density proportional to exp(h Re(m⁻¹v)), 0≤h=β|M|≤β, including h=0; M averages all 81 paths. There is no positivity assumption on the original spacetime Pfaffian. All tests below are retained *gauge* tests; for fine-only Grassmann coefficients the normalized retained Majorana integral is one before performing the original Berezin integral.

To analyze a collection of J edge-disjoint coarse plaquettes, condition on U and all retained edges except one private edge per plaquette. For each face, the acceptable values of that edge form a chord cap of radius δ about a center W fixed by the other edges. This remains so for a reversed link: inversion, and left and right multiplication by the corresponding fixed transports, preserve SU(2) chord. Conditional independence concerns these J retained draws only.

## Optimal one-link envelope

Let A be the δ-cap about the mode m and B the same-radius cap about W. Haar(A)=Haar(B). With f(v)=exp(h Re(m⁻¹v)) and t=f at the boundary of A, one has (1_A−1_B)(f−t)≥0 everywhere (up to irrelevant boundaries); integration proves K_h(B)≤K_h(A). This also covers h=0 without a chosen nonzero M. Next tilt h to β on the fixed centered law: the reweighting factor exp[(β−h)Re(m⁻¹v)] is nowhere smaller inside A than outside. Cross-multiplying the two positive normalizers and integrating over A×Aᶜ shows K_h(A)≤K_β(A) (with its mode still at m). Thus the exact supremum over centers/concentrations for a *single* edge is attained at the cap center m and h=β; no optimality is claimed for a four-link plaquette distribution.

Normalized Haar on unit quaternions in polar angle θ from m is (2/π) sin²θ dθ. Put r=2sin(θ/2), so sin²θ dθ=r²√(1−r²/4)dr and Re(m⁻¹v)=1−r²/2. Hence the lower bound on the missed-target probability is
```
q*(β,δ) = [∫ from δ to 2 r² √(1−r²/4) exp(−βr²/2) dr]
           / [∫ from 0 to 2 r² √(1−r²/4) exp(−βr²/2) dr].
```
The bounds apply to open or closed caps at interior radius; cap boundary is null. Conditional on the frozen variables, couple the J failure indicators using independent uniform seeds to independent Bernoulli(q*) lower indicators. Averaging the conditioning preserves domination. This is a count lower bound for a positive *conditional kernel*, not a signed-measure union bound or a ferromagnetic inequality for the fine fields.

## Limits checked without interchanging a nonuniform approximation

The denominator times β^(3/2) tends to √(π/2), by x=√β r, domination by x² exp(−x²/2) and the half-Gaussian second moment. At δ=L/√β for fixed L>0 the numerator under the same change converges to ∫_L^∞ x² exp(−x²/2)dx, giving q*→Pr(χ₃>L)>0. Consequently for all large β the actual count on the packing is at least a fixed positive fraction of J except with conditional probability exp(−c_L J), uniformly in U. For instance the event count < J q*/2 has probability ≤exp(−J q*/8) by the ordinary binomial Chernoff inequality. On the fixed-orientation torus packing of R106, J comparable to the total number of all coarse plaquettes, so the positive-fraction lower bound also implies a positive lower bound on the fraction of all faces at this thermal threshold. The fixed *small-curvature constant* δ of the compact theorem instead corresponds to √β δ→∞; no positive limiting rough fraction at that fixed radius follows.

At fixed 0<δ<2 the endpoint substitution y=β(r²−δ²)/2 gives the numerator as
```
exp(−βδ²/2)/β × ∫_0^{β(4−δ²)/2} r(y) √(1−r(y)²/4) exp(−y)dy,
r(y)=√(δ²+2y/β).
```
The integrand extended by zero is dominated by 2 exp(−y), and its limit is δ√(1−δ²/4) exp(−y). Therefore q* is asymptotic to √(2/π) δ√(1−δ²/4) √β exp(−βδ²/2). This relative equivalence was established for fixed δ, not asserted uniformly down to L/√β or up to 2. At β=4log N, J≈b⁴ packed edge-disjoint plaquettes in a coarse 4-box, the chance of zero rough faces is ≤exp(−Jq*), with Jq* comparable to b⁴√log N N^(−2δ²). In particular b≈N^γ with γ>δ²/2 excludes the all-good event by stretched-exponential suppression. At equality with a bounded-below proportionality factor, the same upper bound tends to zero but only as exp(−c√log N); this lower-tail argument supplies *no converse* for smaller boxes. On the entire torus, for fixed δ≤1/8, J≈N⁴ and the conditional count exceeds c_δ √log N N^(4−2δ²) except with probability at most exp(−c'_δ √log N N^(4−2δ²)).

## Return to the true signed source

If a failure event has conditional positive kernel probability at most ε uniformly in U, its normalized *absolute* vacuum mass over the fine source law is at most ε(1+Ce^(−cβ²)) by PR #53 proof `critical_mass_subpole_signed_chessboard.md` (`f2f17d338387bba7ef075c905fcffe116fae9151`, commit `548321c0d44bf166c895ad11d69bf25978425a54`), Eq. (1), strict subpole on the native compatible calendar. Its signed vacuum complement therefore has value 1+O(ε(1+Ce^(−cβ²))). For original fixed-degree 2k bare fine marks with bounded sum B of unit-row decomposable coefficients, use that same Eq. (1) with F_k to bound the failure contribution by B(β/c)^k(1+Ce^(−cβ²))ε; this includes original two-mark contacts in their actual polynomial form. This transfers suppression on the failure event, not a nonzero *lower* bound on any signed insertion and not a fieldwise Pfaffian division. No statement about fixed-V denominator, logarithm of a polymer expansion, or far neutral response follows.

## Independent finite replay

`NativeNoiseLower107.lean`: 4 finite declarations (bathtub sign comparison, cross-multiplied radial reweighting, box/calendar exponent, Haar half-angle algebra) compiled with actual Lean 4.36.0 via `lake env lean -t0 -DwarningAsError=true`; each `#print axioms` yielded only propext, Classical.choice, Quot.sound. This is not a formal construction of Haar integrals, χ₃ limits or Wilson source measures. `python3 -I -B verify_native_noise_lower107.py` passed 1,024 exact equal-cardinality comparisons, 2,304 exact ordered reweightings and 59 rational Haar-factor identities. The separate rescaled quadrature diagnostics at β=1,024,16,384,262,144 gave fixed δ=1/8 tail to asymptotic ratios 1.059278,1.003899,1.000245; thermal L=1.5 tails tend to 0.522167190. Numerical agreement is diagnostic only.
