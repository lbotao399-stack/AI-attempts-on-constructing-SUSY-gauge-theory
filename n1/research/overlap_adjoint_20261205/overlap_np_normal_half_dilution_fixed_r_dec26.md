# Rigorous volume dilution of the normal half-power coefficient at fixed lattice separation

Scope: actual normal Gaussian term of the raw nearest-time protected ratio, using the exact scalar axial Fourier response in np-N4-protected-ratio-full-half-coefficient-dec27.md §§1–3 and denominator in np-N4-protected-ratio-harmonic-jets-dec27.md §1. N even, N≥4, all-axis AP fermion momenta q, nonzero periodic gauge transfer k, V=N⁴, one-axis commuting background θ produces internal shifts 2 w θ/N for w∈{−1,0,1}. External Fourier phase exp(iq·r) is unshifted. This proves a coefficient large-N estimate at fixed lattice separation, not interchange with weak-coupling expansion or any continuum limit.

## Result

For the exact finite coefficient G(h)=G0+θ²G2λ+… along each background direction λ, and nearest-time M(h)=M0+θ²mλ+…, there are constants independent of even N≥4 such that

|G0|≤C, |G2λ|≤C/N², M0≥3/784, |mλ|≤C/N².

Consequently

|G2avg−G0 m_avg/M0|≤C/N²,

and the normal normalized half-residue H_normal=−4D/(√c M0)[G2avg−G0m_avg/M0] (D=3√π/4,c=2 equal N) is O(N^-2). This improves a simpler crude O((1+logN)/N²) bound. It does **not** claim the full harmonic term has this bound, that the finite half term vanishes, or that β-dependent remainders are uniform in N.

## 1. Free scalar estimates and discrete shell sums

Use d(p)=distance on Brillouin torus from p to 0, ρ(p)=min(1,d(p)). The Wilson quantities W=3−Σcos pμ and R=sqrt(W²+Σsin²pμ) satisfy 1≤R≤7 because R²=1+2Σ_{μ<ν}(1−cos pμ)(1−cos pν). The denominator R+W is positive except at p=0 and has quadratic zero there: W=−1+|p|²/2+O(|p|⁴), R=1+O(|p|⁴). Hence for u(p)=sin p/(R+W),

|∂^j u(p)|≤C_j ρ(p)^(-1-j), j=0,1,2.

Justification: the denominator near 0 is comparable to |p|², its first derivative O(|p|), second O(1); differentiate the ratio. Away from 0 smoothness and finite compact torus give fixed constants.

AP q mesh has minimum d(q)≥2π/N and p=q+k is its exact permutation for periodic k. Periodic k≠0 has min d(k)≥2π/N. For either mesh, lattice cube counts imply number of modes in d≤t bounded by C N⁴ t⁴ for t≥c/N. Dyadic shell decomposition yields normalized sum ρ^-s O(1) for s<4, O(1+log N) for s=4. Truncated ball radius t≥c/N has sum of d^-s O(t^(4−s)) for s<4. These estimates uniform in mesh N and for AP translated by periodic transfer (exact permutation).

## 2. Exact axial scalar response bounds

Each scalar mode Cνρ(p,q;a,b,μ) is a smooth bounded prefactor −(exp(iq_bμ)+exp(−ip_aμ))/(2(R_p+R_q)) times u_pν u_qρ−u_pρ u_qν. Differentiating the prefactor j times in θ gives bound C_j N^-j; differentiation of shifted u gives N^-j and the above singularity. All statements here at θ=0 only. Thus

|∂θ^j C| ≤ C N^-j Σ_{a+b≤j} ρ(p)^(-1-a) ρ(q)^(-1-b), 0≤j≤2.

For j≤1, exponents sum <4; weighted AM–GM bounds each product by weighted single powers of p,q with that total exponent, and AP permutation shell count makes normalized q sum bounded. Since z=T_ab/V Σ_q exp(iq·r) C, |T_ab|=2 or0 and phase modulus1, obtain naive |z0|≤C, |z1|≤C/N.

For j=2, total exponent 4 only in terms (3,1),(2,2),(1,3); no individual ≥4. Let δ=ρ(k)>0. For δ small, split AP sum into q near zero (<δ/2), p near zero (<δ/2), intermediate region where d(p),d(q)≥δ/2 but one ≤2δ, and far region d(q)≥2δ (then d(p) comparable to d(q)). Near one pole, other factor ≤constant δ^-otherExponent and truncated mesh shell sum ≤C δ^(4−nearExponent), hence O(1). Intermediate ≤C δ^-4 times O(δ⁴) modes. Far terms sum d(q)^-4 from 2δ to1, O(1+|log δ|). For δ bounded below the same split with fixed small radius works. Thus

|z2(k)|≤C N^-2 (1+|log ρ(k)|).

We can improve z0 by using exact wedge rather than estimating both factors separately. At θ=0 no color shifts, p=q+k; u(p)∧u(q)=(u(p)−u(q))∧u(q). For δ small and d(q)≥2δ, geodesic segment q→p remains ≥d(q)/2 from sole pole, so derivative bound gives |u(p)−u(q)|≤C δ ρ(q)^-2. Multiply |u(q)|≤Cρ(q)^-1 and average gives O(δ) since exponent3<4. If d(q)<2δ, d(p)<3δ. Bound each product by (ρ(p)^-2+ρ(q)^-2)/2; both truncated means O(δ²), hence O(δ). For δ=1 the naive uniform bound suffices. Therefore

|z0(k)|≤C ρ(k), |z1(k)|≤C/N, |z2(k)|≤C N^-2 (1+|logρ(k)|).

z_j denotes θ Taylor derivatives or coefficients (fixed factorials irrelevant). Identical bounds for r=0 singleton and finite coherent sum over a=b, so no issue from local axial term or cos(k·r) factor. For a general fixed separation the modulus1 phase is the only property used in the G bound.

## 3. Gauge covariance derivative and second coefficient

For v_μ(θ)=1−exp(i(k_μ+2w_c θ δ_{μλ}/N)), gauge covariance Q(θ)=1/Σ|v_μ(θ)|²; at θ=0 its denominator comparable to ρ(k)². First denominator derivative ≤C N^-1 ρ(k), second ≤C N^-2. Reciprocal differentiation gives |Q_j|≤C N^-j ρ(k)^(-2-j) for j=0,1,2.

G0 is a finite sum over color/µ/spin labels of V^-1 Σ_{k≠0} Q0 |z0|² or coherent singleton analogue. Bound O(1) from z0=O(ρ) (even naive bound k^-2 integrable). The second coefficient of Q |z|² is a sum of four types, each bounded by:

Q2 |z0|² ≤ C N^-2 ρ^-2;
Q1 |z0 z1| ≤ C N^-2 ρ^-2;
Q0 |z1|² ≤ C N^-2 ρ^-2;
Q0 |z0 z2| ≤ C N^-2 ρ^-1 (1+|logρ|).

These are uniformly summable in d=4 by discrete shell counts (log swallowed by e.g. ρ^-1/2). No log N loss. Thus |G2λ|≤C/N² independently N, including the singleton term. No cancellation between different directions required.

## 4. Nearest-time denominator and conclusion

Actual x−y=−e4 raw scalar A=V^-1Σ sin²q4/(R+W). Since R+W≤14 everywhere, A≥(1/14)(V^-1Σ sin²q4)=1/28 for even N≥4 (AP exact trigonometric sum sin² average1/2). M0=3 A²≥3/784. A upper bound follows from u bound; Bλ=V^-1Σ cos q4 ∂λ uλ and Cλ=V^-1Σ sin q4 ∂λ² u4 have bounded absolute value because powers ρ^-2 and ρ^-3 are summable. Exact mλ=(8/N²)(A Cλ+Bλ²) therefore O(N^-2). No assumption about matching sign or value across finite N.

G2avg=(3G2_s+G2_t)/4 and m_avg analogous obey same bounds. Subtract G0 m_avg/M0 and divide by M0, yielding claimed O(N^-2) bound. For a different fixed lattice separation denominator may vanish or lack uniform lower bound; no ratio conclusion there without own lower bound. If lattice separation grows with N (physical profile), M0 can decay and this estimate is insufficient. Separately the toron Mellin expansion is fixed finite N; this establishes coefficient dilution, not uniform remainder or nonperturbative physical continuum statement.

No score, no branch writes.

## 5. Harmonic residue dilution and total bound

The constant-link harmonic piece also vanishes at coefficient level, faster than the normal piece. Use the exact central constant-link construction in the harmonic-jets memo and residue formula (10) in np-toron-protected-ratio-next-half-residue-dec27.md. All statements here use h dimensionless toron coordinates with links exp(hμ/N), and h in a fixed radius ball of the twelve real coordinates. Extension to complex variables is algebraic (inverse link exp(−hμ/N), not anti-holomorphic conjugation).

At h=0 the Wilson kernel H0(p) on the 12-dimensional spin/color space has |H0|=R≥1 and ≤7 uniformly p,N. The literal H(p,h) formed from finitely many exp(hμ/N) terms is uniformly analytic in h/N in a fixed complex ball. Therefore the positive spectral projection is analytic in h/N there using a fixed contour about [+1,+7] separated from [−7,−1], with uniform resolvent bound by Neumann perturbation of H0. D=ΓK+(1−Γ)/2 inherits bounded homogeneous Taylor coefficients D_j(p,h)=O_j(N^-j) on bounded h, independent p,N. This is a statement for fixed orders, not an inverse-D uniform analyticity radius.

The free inverse K0=D0^-1=I−i γ·u(p), with |K0|≤Cρ(p)^-1. Its homogeneous coefficients for finite N near h=0 obey exact inverse recursion

K_j=−K0 Σ_{l=1}^j D_l K_{j−l}.

Induction bounds ||K_j||≤C_j N^-j ρ(p)^(-1-j): each term has N^-j, pole bound ρ^(-j+l-2) ≤ρ^(-j-1) for l≥1. The centered propagator components at order j>0 are −K_j Ci; Fourier factor has modulus1. AP mesh sums from §1 for j=2,3,4 give

||B2||≤C N^-2, ||B3||≤C N^-3(1+log N), ||B4||≤C N^-3,

where B collects centered mismatch and axial local singleton components at fixed test sites. The latter bound follows from normalized ρ^-5 sum O(N) by shell count down to c/N. B starts at degree2 by flat-rank-one vanishing (single-link-direction tangent): derivative at zero in every coordinate direction vanishes. These bounds require only a fixed finite number of spin/color/site test components. The quadratic Wick residue F4=P(B2,B2) is O(N^-4), while F6=2P(B2,B4)+P(B3,B3) is O(N^-5+N^-6(1+log N)^2)=O(N^-5). This formulation includes local singleton products, regardless of additional reflection cancellation of their quadratic source jet.

Denote O(4) column averages of raw F4,F6 by u_raw e2 and v_raw e1 e2+w_raw e3. Their coefficients inherit pointwise homogeneous bounds by fixed finite interpolation: evaluate on a fixed rank-two diagonal matrix (e2>0,e3=0) to determine u and v, and on a fixed rank-three diagonal matrix to determine w. Scale these matrices inside the chosen ball; inverse interpolation coefficients independent N. Angular averaging over compact O(4) preserves uniform bounds. Thus u_raw=O(N^-4), v_raw,w_raw=O(N^-5).

The actual vacuum leading normal amplitude c0Z=c00+αe1+… has α/c00=(−1/3+4Δ_N)/N². The previously audited AP-versus-periodic heat-sum theorem proves Δ_N/N²→ln2/π², hence α/c00=O(1). Actual invariant coefficient u=c00 u_raw; v/c00=v_raw+(α/c00)u_raw=O(N^-4); w/c00=w_raw=O(N^-5). The exact action P6=−c T/(3N²) is O(N^-2) on bounded h for equal extents c=2. Thus f4P6/c00=O(N^-6), and its averaged coefficients x,y,z (of e1 e2²,e2 e3,e1²e3) divided by c00 are O(N^-6) by fixed interpolation on independent values of λ1,λ2,λ3; such points exist since the three nonzero symmetric polynomials are independent, e.g. rank-two first isolates x and two distinct rank-three sets with distinct e1²/e2 isolate y,z. For the actual nearest-time source the exact hypercubic averaging simplifies x=−2uc/(9N²), y=uc/(3N²), z=0, also giving these bounds.

The exact harmonic numerator contribution to normalized half coefficient is 4 c^-3/2 X/(c00 M0), with X from Eq.(8) of residue memo: a fixed linear combination of v,w,x,y,z and universal constants. Hence X/c00=O(N^-4). Its leading log ratio b2_harm/b0M=3 u_raw/(c M0)=O(N^-4). Denominator half ratio a1M/b0M=a1Z/b0Z−(4D/√c)m_avg/M0=O(1), because a1Z/b0Z=−6√(2π)(Δ_N+1/8)/N² and §§3–4 give m_avg/M0=O(N^-2). Subtracting this term preserves O(N^-4). We do not assume a cancellation of vacuum density term in harmonic residue.

Therefore, for the actual nearest fixed lattice separation,

H_harmonic = O(N^-4), H_normal = O(N^-2), H_total = O(N^-2).

The raw protected ratio half coefficient itself is −H_total/4, same bound. A finite N=4 nonzero interval does not contradict the bound; it demonstrates a finite coefficient that can disappear in the coefficientwise large-N limit. This does not prove uniform control of the fixed-N Mellin remainder, nor interchange with β~log N, nor continuum scaling at moving lattice separation. It also says nothing about physical normalized SUSY Q action. No score.
