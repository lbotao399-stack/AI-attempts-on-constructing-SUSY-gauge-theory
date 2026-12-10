# R121: the genuine uniform pairing interpolation allows a much larger local order

D06 Issue #300 / PR #303; original Wilson–Majorana only, human operator Renko6626, native Dot root verification of the independent refinement originating in blocks_review121. Input 07dd3c7a5f78a164b0e4d498e0819affc06e94b1; main 30547abd7e244914dc7db866fa854e93794b83bb; frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Actual original all-AP strict inner subpole β=4 log N. This is an strengthening of blocks121's local-plaquette condition, NOT a new numerical site visit cap or a full hard physical bound.

## 1. Extra moment from the actual uniform box integration

R120 walk_review120 proves an MGF for an arbitrary direction-independent radial interpolation t∈[-1,1]. In the actual paired derivative integral of R120 heat120/R121 blocks121 §3, however, the *final real wavefunction rotation* has t uniformly distributed on [-1,1], independently of theta and the angular direction. This follows from [G(theta)-G(-theta)]/2=theta∫_{-1}^1 G'(t theta)dt/2, taken independently in every odd-prefactor variable; the first derivative interpolation s∈[0,1] belongs to the coefficient, not to this final rotation. Thus we may use the stricter auxiliary law for this paired integral ONLY. The derivative is evaluated at this base before choosing the local cutoff; it does not differentiate the interval probability or cutoff.

Let pi_beta be the normalized true theta² v_beta(g) dg law, theta fundamental eigenangle, z=β 2sin(theta/2). Its limit radial law is M/3, with all fixed exponential moments below rate 1 uniformly integrable, by R120 angular_levy120 and its independent review. For G=exp(t theta L), E G=alpha I with 0≤1-alpha≤C/β² as in R120. For unit quaternion direction v and Y=β<v,G-alpha>, the scalar component goes to zero uniformly in bounded z; the spatial part tends to t z <v_vec,n>. On compact z, difference tends uniformly to zero in v,t, and |Y|≤z+C/β provides the same uniform integrable domination as R120, using q' strictly between q0=.99 and 1. Uniformity for all |q|≤q0 follows by applying the continuous centered Taylor quotient (exp(qY)-1-qY)/q² (with its value Y²/2 at zero). The limit projected MGF is maximal for |v_vec|=1 by the nonnegative even coefficients of the spherical cosine integral. Its explicit even series now has the additional uniform-t factor:

    Mproj(q)=((1-q²)^(-1/2)+2 asin(q)/q)/3
             = Σ_{k≥0} B_k q^(2k),
    B_k=binom(2k,k)/4^k · (2k+3)/[3(2k+1)],
    Mbar(q)=∫₀¹ Mproj(qt)dt=Σ_{k≥0} B_k q^(2k)/(2k+1).               (1)

All equalities at q=0 use continuity. This derived uniform law does not replace the physical state; all physical weights still require the site-relative bounds in blocks121.

At q0=99/100, Mproj(q0)<7/2: 100/sqrt199<100/14, 2asin(q0)/q0≤pi/q0<22/(7q0), sum divided by 3 <7/2. For k=0..120 put b_k=B_k q0^(2k), and
```
 U = sum_{k=0}^{120} b_k/(2k+1) + [(7/2)-sum_{k=0}^{120}b_k]/243 .
```
The positive remaining coefficients have 2k+1≥243, so Mbar(q0)≤U. The exact rational script shows
```
 U < 1+L+L²/2+L³/6 < exp(L),   L=187/1000;
 (U-1)/q0² < .22.
```
For orientation, U≈1.205211874 (not used as a certificate). The increasing positive-coefficient ratio (Mbar(q)-1)/q² attains its maximum on [0,q0] at q0. The strict numerical margins and uniform centered Taylor comparison above therefore prove, for all sufficiently large β and **true uniform interpolation t**, uniformly in unit v and |q|≤q0,

    log E exp(qY) ≤ (.22) q²,   log E exp(q0 Y) ≤ .187.             (2)

The first inequality follows from E Y=0 and eventually E exp(qY)≤1+.22 q². For the fixed-q inequality use the strict bound Mbar(q0)<exp(.187) and the same tail comparison. For scalar weights in [0,1] multiplying the conditional increment, use convexity of the centered MGF on each nonnegative ray; the quadratic bound holds also on the negative ray. No claim at q=1, no explicit β onset.

## 2. Updated exact local cap

Use the unchanged R120 martingale recursion and net with a=199/200. On a genuine spatial face p let n_p be the total marks on its active edges (at most four edges), and s_p be its sum of resultant chords. Now require

    n_p ≤ (9/40) β      for each actual spatial plaquette p.         (3)

Write B=.22·9/40, q0=.99, h*=a q0 d-.187·9/40, d=.43 and c'=2(1.01)^3, c''=c'+1/500. The same q-optimization as blocks121 gives:
- on r≤r*=2Bq0/a, quadratic tail rate a² r²/(4B)>c''r² for r>0;
- on r*≤r≤d, fixed-q rate a q0 r-.187·9/40, with spill coefficient minus c''r² a concave quadratic strictly positive at its endpoints.

Exact guards give h*=.3814965>3/8 and h*-c''d²=.0001213902>0; r*<d, and the small-argument coefficient is >5. The bounded deterministic drift is unchanged (n_p=Oβ). Hence each face has

    E[1_{s_p≤d} exp(c'β s_p²)]≤C,   P(s_p>d)≤C exp(−h*β).

For near product use the same generalized Hölder, exponent four, on the independent auxiliary link rotations (each actual stored spatial edge is in four actual spatial faces) to get e^{Cm}; use a simple union for far ≤C m exp(−h*β). This uses m=oβ, n≤C₀β as before, and keeps physical J signs, original X/T reference, complex polar Young and actual derivative circles unchanged. Thus (4),(5) of blocks121 hold for the actual paired integral under the larger local cap (3) with this h* and bare far factor C m (not K^m). All derivative prices and the shell summation still remain. No additional physical conclusion is drawn from the smaller bare angular cost.

This significantly relaxes the original auxiliary n≤β/27 constraint and even the local n_p≤β/27 condition, but **does not prove** admissible δ≥1/32, a physical midpoint error after summing all derivatives, or complete high-revisit V. The actual remaining site commutator, physical contacts, angular H3, tuned trajectory and D10 remain open. The analytical proof of uniform paired law and Hölder is not represented as Lean mechanization.

Finite Lean checks numeric guardrails; exact Python checks the 121-term rational projection bound and many optimized interval points. Independent review by the original blocks reviewer is required.

Root actual companion replay: native Lean 4.36/mathlib lake env lean -t0 -DwarningAsError=true Uniform121.lean exit 0, eight finite declarations with only standard propext/Classical.choice/Quot.sound, no sorryAx. python3 -I -B verify_uniform121.py exit 0: 121 exact positive projection terms and uniform t coefficient checks; 4,301 rational optimized tail guards. Independent review develops the strict uniform law and additional checks separately.
