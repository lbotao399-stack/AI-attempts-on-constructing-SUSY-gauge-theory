# R122 — an all-order local-face far gate in the actual Wilson electric midpoint norm

D06, Issue #300 / PR #303, human operator Renko6626; independent native Dot Astra research lane, no Codex. Original Wilson–Majorana AP, strict inner negative subpole, β=4 log N, late even calendar and actual signed normalization of R118–121. Input PR head f644b98f03e5349847554c022d3209b81f62e035, main 30547abd7e244914dc7db866fa854e93794b83bb. Uses R121 tilt121 (0f215182fa146909629a0bf10023acacc5d290e8), tilt_review121 (8c1996fa7e21218f20ed5691bf9a141abecda5ad), R120 angular_levy120 and review (5af29bd3a5a24728ca43f92eb93b9ddd50ead381, f8efb3937bf870f73356cec0946fe16d06e95604), R118 twocut118 (088349c41de0ce0723df2b5333bb0367c78a1885) and the actual R116 joint spin MGF on X identified there.

**Result.** Keep the R118 shape S=.27ℓ+3.9M≤.60β. For the actually conjugated coefficient leg a write d_e=d_(a,e), D_e=d_e+d_(b,e) the original finite bandwidths. On every spatial plaquette p require ONLY
```
Q_p = Σ_(e in p) d_e D_e ≤ β(1+ℓ)/2800.
```
This no longer restricts Σ_all e d_e D_e to that cap. For each ordered angular-log kernel term let x_p be the sum of INDIVIDUAL chords of all its jumps on links in p, x the analogous unrestricted sum. Choose fixed smooth real [0,1] gates φ zero on s≤.428, one on s≥.43, and ψ zero on s≤500, one on s≥501. Then the whole, all-orders multiplier
```
      Φ = 1−(1−ψ(x)) ∏_p (1−φ(x_p))
```
in the genuine original midpoint k exp(ad F₀)(a)b k⁻¹, and its adjoint, costs at most poly(β) exp(−.37664 β) in the original X thermal L² norm after raw tuple summation. Squared bound poly(β)N^-3.01312. The complementary series is supported on x_p≤.43 on every actual face and x≤501. These are bounds on ordered real jump integrals, **not** independence or constraints on physical gauge links. They imply the corresponding bounds on sums of resultant chords at real wavefunction interpolants |t_i|≤1, by bi-invariance, the triangle inequality and monotonicity of 2 sin(|t|θ/2). This does not prove the J-dressed norms of that complement. This is a DIFFERENT gate from R121; it removes the global restriction on total degree spend for a local gate, not a bound for R121's globally gated series at larger spend. The restriction is on visits and bandwidth, not the number of jumps, so it also covers arbitrarily high mark order on a single face of any admitted raw tuple.

## Exact signed union and true multidimensional marked symbol

Only faces incident to supp(d) matter (at most 4(ℓ+O(1))); each stored spatial link lies on exactly four faces. Each commutator jump is labeled by its stored link, and x_p is additive over successive jumps even if the final link translations cancel. The gate is invariant under inversion of any individual shift. Do **not** apply a positive-measure union bound to the signed operator series. Expand 1−∏(1−φ) into its exact alternating subset sum, and ψ∏(1−φ) into its exact alternating subset sum. For a nonempty subset I of k faces, write m_e=# selected faces touching active edge e, r=max m_e, λ=k/r; thus 1≤r≤min(4,k), λ≥max(1,k/4). Give each face a real tilt q_f=.88/r if ψ is absent. A Fourier variable τ_p is conjugate to x_p. Use the usual Fourier inversion of g(s)=exp(−q_f βs)φ(s). Its L¹ transform norm, including any convention constant, is ≤C(1+β)^C exp(−q_f β·.428), uniformly q_f∈[.195,.88], from L¹ norms of g and g'' and integration by parts. Product inversion yields, for the entire marked exponential at each vector of frequencies, the edge-by-edge R121 actual electric-log symbols
```
F_(w_e)(n) = ∫ exp(w_e u) (1−φ_n(θ)) νβ(dg),
w_e = m_e q_f β + i Σ_(p touching e in I) τ_p .
```
Unmarked edges use exactly F₀. The notation φ_n here denotes the normalized SU(2) character, not the cutoff. The actual midpoint has exponents F_(w_e)−F₀/2 for a and −F₀/2 for b. There is no conjugation of b by a marked operator. In the adjoint both exponents reverse sign and conjugate, with raw order reversed. The integrated logarithms are central; individual jumps need never commute. The derivation holds first with a positive lower radial cutoff by finite intensity and Fubini. On finite PW rectangles all cutoff symbols converge by paired second-order domination, uniformly bounded independent of the frequencies. At each fixed β and tuple, before using the sharp weights below, the R121 review §2 finite-β all-parameter magnetic MGF envelope (one possibly large constant for all links and cutoff) gives convergence on thermal columns by truncation and dominated convergence. The same locally uniform argument on the auxiliary order-generating disk |ζ|≤2 justifies the sum of the integrated coefficients. Then price the limiting uncut F₀ exactly on unmarked links. No assertion of unpaired absolute thermal jump integrability is used.

## Fractional incidence price for the actual one-cut spin law

For a selected edge t=m_e/r∈[1/4,1], Re w_e=.88t β. At an unselected edge t=0 and w_e=0. The exact R121 character telescope, |φ_m−φ_n|≤|m²−n²|u²/6, yields |ΔF_w|≤A(t) p(j,d)/β, with A(t)=∫exp(.88t z)Mβ(dz)/3, p=4jd+2d²+3d. This involves actual finite-β Mβ, uniform in all imaginary parts and spin neighbors. Strict asymptotic endpoint bounds A(1/4)≤7/3 and A(1)≤127/15 hold cofinally. In fact the exact one-sided limit at q=.88 is
```
L(q)=(3−2q²)(1+2 asin(q)/π)/(1−q²)^(3/2)+2q/[π(1−q²)] <25.4.
```
Use π>3.14, √(1−q²)>.4749 and sin(1.076)>.88 by the degree-seven alternating lower Taylor term. At q=.22 use 1+2 asin(q)/π≤2, 2/π<1 and √(1−q²)>.97 to get L<7. A(t) is convex as an integral of positive exponentials (for every finite β); on [1/4,1] it is bounded by the chord between these two rational upper endpoints. This proof uses no high-frequency phase cancellation.

Use R121's tuple-spin output-superlevel bound on the two consecutive multipliers, including reversal. At an unmarked edge a is conjugated by +F₀/2 and b by −F₀/2, so the common half only costs p(j,D)/2β in norm. At a selected edge add A(t)p(j+d_b,d)/β, and price j with a single original joint X MGF at the final input, as in tilt_review121 §3. The local Q_p cap implies each d²≤β(1+ℓ)/2800, so d/β≤.029 eventually; D/β≤.16. Thus the same cosh bound with magnetic scale .95 and cutoff 1.4 works uniformly. Small visits cost o(1)ΣD, large magnetic conversion prefactors also o(1)ΣD, independent of face subset and frequencies (uniform since A≤26/3). With C=(.60/2)(4/.95)² the resulting norm exponent per edge, before o(1)D, is bounded times β by
```
D² + 4 A D d + C(D/2 + A d)²
 ≤ 2.34 D² + [4A+C(A+A²)] Dd.
```
For unmarked edges use A=0 in this formula since only the common half is needed. For marked edges the square bracket is ≤463 t: 4A+C(A+A²) is convex and increasing at nonnegative A, so it suffices at the chord endpoints t=1/4 and t=1; at 7/3 it is <51<463/4, and at 127/15 it is <461<463. In particular one does not pay the hottest-edge constant on every link touching an overlapped face. Summing with actual edge incidence gives
```
   log price ≤ 2.34 ΣD²/β + (463/(rβ)) Σ_(p∈I) Q_p + o(1)ℓ + O(1)
             ≤ 2.34 ΣD²/β + (463/2800) λ(1+ℓ) + o(1)ℓ + O(1).
```
All quantities are norm exponents, not squared exponents, and no spin measurements are inserted in the physical source. The bound for both orientations keeps the actual originally conjugated leg.

## Subset entropy and total-chord guard

For the first unit of λ, R118's ΣD²≤ℓ M+O(β), 4·.27·3.9ℓ M≤S², .27ℓ≤S give a norm cost ≤.95 S+o(ℓ)+O(1), since 2.34·.60/(4·.27·3.9)+463/(2800·.27)<.95. For every excess unit (λ−1) the price is <.37 β since (1+ℓ)/β≤2.23 eventually. Fourier inversion of all k faces earns .88·.428·λ β. Net negative exponent after paying the first shell debit is at least [.37664+.006(λ−1)]β. For k≤4, polynomially many subsets and transform prefactors suffice. For k≥5 there are at most (Cβ)^k subsets and at most [C(1+β)^C]^k transform prefactor, uniformly. Since λ−1≥(k−4)/4, the excess exponential absorbs the whole cardinality and prefactor sum with at most a fixed polynomial in β left; no exp(Cℓ) loss. The R118 raw q_hop=.185 and 50^M shell sum retains a positive length margin from the .95 coefficient.

If ψ is present, use q_g=.10 on x, q_f=.78/r on selected faces (no faces when k=0). Then 0≤Re w_e/β≤.88 on every active edge even with both kinds of marks; include a global frequency in each w_e. Charge ALL links by the earlier R121 universal price [2.34 ΣD²+481 ΣdD]/β+o(1)ℓ+O(1). Using dD≤D² and the shape bound this is ≤42β+o(1)ℓ+O(1), since (2.34+481)·.60²/(4·.27·3.9)<42. The ψ transform alone earns 50β, and each selected face further earns ≥(.78·.428/4)β>.08β. The subset-Fourier sum is now geometrically negligible even without any local shell debit, and the raw R118 length weights pay o(1)ℓ. Combining the two subset sums proves the stated far bound in the original Hilbert norm and its adjoint. The number 501 is only an absolute total-displacement guard, not a physically sharp constant.

**Strict difference of numerical domains.** Take 32 distinct yz plaquettes based along an x-line with spacings five; on a first spatial NB leg traverse d=⌊.001β⌋ turns around each, using straight x-paths connecting consecutive bases. A second leg can take its reverse. Each leg is internally nonbacktracking; this illustration concerns the admitted raw multi-leg word geometry, not a statement about the nonzero coefficient of any specific contraction. ℓ=8·32d+O(1), M=2d+O(1), S/β→.07692<.60; maximal face spend is 8d²+O(1), total spend 8·32d²+O(1). Thus max_p Q_p/[β(1+ℓ)]→.001/32<1/2800 but Σ dD/[β(1+ℓ)]→.001>1/2800. Many distinct genuine revisited links therefore become available at both legs. A single heavily revisited face still need not be admitted. The R121 repeated-plaquette counterexample to blindly retaining the unmarked real-tilt price still stands. No claim about projected physical high-spin lower bounds, contacts, a site row, D06 or new G.

**Evidence boundary.** Tilt122.lean checks finite numerical and incidence-price algebra; verify_tilt122.py checks actual cubic face incidence, signed subset-gate algebra, the edge-frequency assignment, fractional prices, and the distributed NB example with exact arithmetic. The original thermal estimates and Fourier resummation above are analytic, not claimed fully formalized. Human operator Renko6626; independent AI review requested. No score change.
