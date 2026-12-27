# Original p0 uniform raw curvature second moment by matched axial-tree pressure
Signed 947_breaking_scope Dec27. Genuine unconditional improvement over prior O(log x) pressure moment, same original admitted AP massless positive measure, fixed physical period and beta trajectory. No change to collar or physical action. Does not by itself bound inverse-weighted current.

## 1. Exact axial Haar gauge fixing and matching pressure upper
Finite periodic gauge lattice n⁴ sites, V=n⁴, 4V positive links. Choose axial spanning tree: every nonwrapping positive direction1 bond along each fixed transverse line; then nonwrapping direction2 on x1=0 hyperplane; direction3 on x1=x2=0; direction4 on x1=x2=x3=0. Count (n−1)(n³+n²+n+1)=V−1, connected acyclic. Standard exact Haar change: site frame along tree (root fixed) absorbs tree links; other links transformed by endpoint frames, Haar product invariant conditional tree. Gauge-invariant scalar p0 and action independent frames; AP spin sign kept by sitewise periodic gauge transform. Thus integrate non-tree 3V+1 links independently Haar, tree links identity.

Original normalized Wilson action S=Σ_p(1−½tr U_p), physical p0=positive Pf(CD) with half-overlap contraction ≤1, smooth fixed collar weight w(U_p) (if admission hard indicator use same; upper ≤C per plaquette). Constants e^β per face canceled from partition consistently. Let Z(β)=∫ p0 e^-β S ∏w dHaar with literal admitted weight fixed while varying β; original real value at β_bare. Drop all unselected nonnegative action terms and p0≤1 for upper, collar ≤C^{6V}. Choose triangular selected plaquettes:
for μ=2,3,4 and x1=0..n−2 all other coords, face (1,μ) after tree gauge is U_μ(x+e1) U_μ(x)^-1 exactly (both direction1 edges tree, even transverse wrap). Successive Haar change along each line from U_μ(1..n−1) to these plaquette ratios, holding base U_μ(0), is bijective Haar-Jacobian1. All such lists independent. Remaining base variables on x1=0, for μ=3,4 use (2,μ) x2=0..n−2 likewise, then (3,4) on x1=x2=0 x3=0..n−2. Each later ratio reads only retained base variables from earlier step, triangular so simultaneous Jacobian1. Number selected
 M=3(n−1)n³+2(n−1)n²+(n−1)n=3V−n³−n²−n.
All remaining free links integrate Haar1. Each selected plaquette integral z(β)=∫SU2 exp[-β(1−cos θ)]dHaar≤C β^-3/2 (θ∈[0,π], Haar sin²θ, 1−cosθ≥cθ²). Hence
        log Z(β) ≤ −(3/2) M log β + C V.                       (1)
This is stronger than dropping all links independent, and matches lower leading exponent up to O(n³) boundary toron/wrap counts. No gauge action lower or Pf sign estimate beyond actual p0 positivity used for upper.

## 2. Matching lower on actual non-tree small-link chart with p0 retained
Restrict non-tree logs U_e=exp(iσ·A_e), |A_e|≤r=c β^-1/2, all tree links identity. Plaquette chord≤4r by unitary triangle, so actual original fixed collar positive uniformly near identity (its actual smooth factor bounded below c>0; if no plateau choose compact neighborhood; admission satisfied for large β). S≤C V r² hence e^-β S≥e^-CV. Haar density in each small log ball bounded below constant per link, so gauge measure ≥e^-CV times Lebesgue product. Need actual p0 integral, not assume p0 close to flat pointwise (physical min eigenvalue tiny).

Free flat p0(0)≥e^-C V uniformly original all-axis AP: free half-overlap singular λ(p)≈c|p| near only massless p=0, bounded below away there. AP momenta have min norm≥c/n. Count dyadic momentum shells ≤C V 2^-4k (plus endpoint O1), sum -log λ≤C V by summable k weights. Pf magnitude square root det, finite spin/color multiplicities bounded. Orientation actual positive. Thus flat lower e^-C V.

For ANY fixed real direction ω in product of non-tree unit balls (max radial norm1), define p_ω(z)=actual oriented Pf for complex-scaled logs r z ω, tree fixed. Holomorphic on disk |z|≤R0 for any fixed large R0 once β large: adjoint links analytic via exp and inverse, Wilson H holomorphic extension (use inverse, not conjugation of z), operator difference from free ≤C R0 r, fixed free gap ⇒ analytic sign spectral contour around ± bands, D holomorphic uniformly bounded norm. Exact skew of C D extends from real z by analytic identity. Pf polynomial in matrix entries, |Pf|²=|det|≤∥CD∥^{12V}; hence |p_ω(z)|≤e^{C V} uniform direction on disk. For real t∈[0,1] actual p0≥0 and admitted, no singular-stratum problem. This is literal analytic Pf, not log Pf or inverse.

Truncate Taylor at degree m=ceil(c1 V). Uniform error on |z|≤1 ≤C e^{CV} R0^-m. Polynomial evaluated at zero P_m(0)=p0(0)≥e^-CV. Lagrange interpolation on m+1 equally spaced real nodes t_j∈[1/2,1] gives |P_m(0)|≤(C0)^m max_j |P_m(t_j)| with universal C0 (explicit weights: numerator |∏_{k≠j} t_k|≤1, denominator (1/(2m))^m j!(m−j)!, sum ≤(2m)^m 2^m/m!≤(4e)^m). Choose fixed R0>2 C0 and c1 large enough that Taylor error e^{CV}R0^-m≤(1/2)e^-CV C0^-m. Thus some node p_ω(t_j)≥e^-C'V (positive real). Cauchy derivative on interval ≤e^{C V} (uniform disk margin), so adjacent subinterval length ≥c e^-C''V within [1/2,1] has value≥(1/2)e^-C'V. Hence
      ∫_{1/2}^1 p_ω(t) dt ≥ e^-C'''V
uniform direction. No V log V cost, degree m proportional V.

Product of non-tree log balls is star-shaped, real dimension d=3(3V+1). Radial cone measure t=max_e |A_e|/r∈[0,1] has normalized density d t^{d−1}, independent direction distribution (homogeneous Lebesgue scaling; exact disintegration). On t≥1/2, t^{d−1}≥2^-d=e^-CV. Integrate uniform radial lower, Haar Jacobian/collar/action lower e^-CV, product-ball volume c^N_links r^d. Obtain
      log Z(β) ≥ −(3/2)(3V+1) log β − C V.                     (2)
This adapts previous radial Pf pressure method to axial non-tree chart, actual AP gap and all true massless sectors. No assumption nonzero p0 pointwise at scaled field; integral lower enough.

## 3. Uniform original raw action/curvature moment
For fixed original β, vary ONLY scalar Wilson coefficient to β/2 keeping same admitted collar, p0 and finite lattice; auxiliary draws integrate to1 as original identity, no source reweight. log Z convex and derivative −Eβ S. Hence
 Eβ S ≤ (2/β)[log Z(β/2)−log Z(β)]
 ≤ C/β [V+(n³+n²+n+1) log β],
by matching (1)–(2). On actual fixed physical period n=d/a→∞, β≈x≈log 1/a, boundary/V×logβ→0. Thus E0 S/V≤C/β uniformly large cutoff. Original all-axis AP spin lattice translation invariant in gauge scalar p0 by sign-correct translated fermion unitary, periodic gauge links; sum over plaquette orientations finite. So each nonnegative plaquette s moment ≤C/β. Literal raw clover F finite signed average of transported plaquette antisymmetric parts, squared norm ≤C sum local plaquette s; bare g=2/√β ⇒
                   sup_{v,N late} E0 |F_v/g|² ≤ C.          (3)
Bounded polar trivial pointwise. Physical raw f_x=a² h_x normalized smooth spin profile gives E0||f||²≤C a⁴ V=C_d, removing previous log x factor in ordinary raw source trace. Applies to original P0, not p_m, no independent field/inverse product. Could sharpen previous harmonic lift tail/covariance errors accordingly.

Consequence exact low complement: on any actual high observation Q with FIXED microscopic h and true P H P≥c/h² (e.g. accepted ternary fixed-cap h=3 gap), orthogonal harmonic W satisfies ||E K W||≤C h² q from previous sharp transfer. Thus for arbitrary documented raw Y/polar physical f,
 E0||E K W f||² ≤C h⁴ a² δ² E||f||²≤C_h a² δ².
This fully pays the direct complementary low-window branch at one fixed microscopic observation step, without coherent decomposition or pressure log. The remaining observed harmonic coarse source and repeated scale transfer still separate, no Cobs full closure or grade. Signed.
