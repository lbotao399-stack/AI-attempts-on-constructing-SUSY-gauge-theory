# Uniform flat-holonomy control of the free K–J reader and exact limitations of conditioning

26/27 Dec UTC. Ordinary free/flat-sector calculation, not the interacting gauge integral. Companion free centered-clover artifact, H4 source mixing, deterministic Wick and overlap external P2 notes. The aim is to distinguish normalization artifacts from a nonperturbative local Q-action.

## 1. Uniform curvature and spin estimates on a flat commuting toron

Take commuting flat SU2 holonomies on the equal-side n⁴ lattice of spacing a and physical side d=na. In a flat local frame, gauge links are identity and charged adjoint components have boundary phases ±θ∈(R/2πZ)^4. Neutral gauge and spin components are unshifted except the all-axis AP spin phase π=(π,π,π,π). Thus gauge charged momentum mesh shifts by ±θ and spin charged shifts by π±θ. Let φ=π+θ modulo 2π, represented in [-π,π]^4, δ=|φ|; the minus spin phase is −φ modulo 2π. Treat only Gaussian fluctuations in each such flat sector, with exact covariant gradient quotient and harmonic-mode removal where a zero exists. This is not a claimed decomposition of the actual interacting gauge law.

In midpoint link convention the exact linear centered clover is i cos(pμ/2)cos(pν/2)(hat pμ Aν−hat pν Aμ), with hat p=2sin(p/2). The same-duality covariance is constant tensor T plus R(p) whose differentiated bounds are O(|p|^{2−j}); its Fourier coefficients are O((1+|z|)^−6). For a shifted mesh the Poisson image sum acquires unit phases only, so its absolute remainder bound is independent of θ. At gauge phases with no exact zero the constant tensor is the twisted discrete delta, vanishing away from coincidence. If a covariant harmonic zero is excluded it additionally gives −T/d⁴. Hence for physical separation r (minimal torus distance, a≤r≤d/4), uniformly in flat holonomy,
 |G_FF^{++}(r)| ≤ C(a²r^-6+d^-4).
This is stronger than an estimate of the underlying A covariance, which can diverge near gauge-soft θ=0. It uses the curvature derivative exactly.

For massless centered half-overlap spin, physical Fourier multiplier is a i γ·sin(p)Ci/(ω+w), where w=W−1, ω²=w²+sin² p; leading 2 i γ·k Ci/k². Uniform free gap of H0 is [1,7], but not gap of D. Delete the nearest charged soft momentum φ/d only for purposes of a decomposition, not from the actual source. All other charged modes have |k|≥c/d and obey the same dyadic AP summation estimates (shifted mesh) as the earlier free-clover proof, giving separated kernel O(r^-3). The nearest mode contributes at most C d^-3/δ for δ>0. On neutral AP modes no small δ arises. Consequently
 |r^7 <K S>_{0,θ}| ≤ C[(a/r)^2+(r/d)^4][1+(r/d)^3/δ].
At exactly δ=0 the divided Gaussian spin expression is undefined; the undivided Pfaffian-minor polynomial must be used. This is an estimate of flat-sector tree artifacts only. The ordinary perturbative terms of positive order can involve the soft gauge potential; no θ-uniform claim for those terms is made.

## 2. Uniform free Pfaffian ratio near the AP-canceling holonomy

At each dimensionless covariant momentum p, D†D=d_D(p) I₄ with d_D=(1+w/ω)/2. The determinant of the 4×4 spin block is d_D², so Majorana Pfaffian modulus for all modes is ∏ d_D. Choose positive orientation on the connected nonexceptional flat-phase complement. This yields no sign ambiguity in its modulus and agrees with the positive branch of the standard overlap vacuum. Near zero, log d_D(p)−log |hat p|² is constant plus an O(|p|²) symbol with derivatives O(|p|^{2−j}); away from zero it is smooth periodic. Extend with its constant at zero. Its Fourier coefficients, except the constant, are O((1+|z|)^−6). The difference of its shifted n⁴ mesh sums at arbitrary phases φ,ψ is therefore O(n^-2), since the constant cancels and n⁴∑_{m≠0}|nm|^-6=O(n^-2).

It remains to compare the scalar lattice Laplacian determinants. Put λ(p)=|hat p|² and
 T_n(φ,t)=∑_{k mod n} exp[−t λ((2πk+φ)/n)].
For nonzero φ,ψ, log det ratio = −∫₀∞(T_n(φ,t)−T_n(ψ,t))dt/t. Use t=n²s. By Poisson:
 T_n(φ,n²s)=n⁴∑_{m∈Z⁴} e^{i m·φ} p_{n²s}(nm),
 p_t(z)=inverse Fourier coefficient of exp(−tλ).
For t≥1, differentiation M times and integration over the periodic momentum torus gives ||∂^M exp(−tλ)||₁ ≤ C_M t^{(M−4)/2}. Indeed near zero λ≈|p|², its first derivative is O(p), all higher derivatives bounded; each term has t^j times at least 2j−M first-order factors of p if this number is positive. Gaussian integration supplies the claimed exponent. Away from zero exponential suppression pays all factors. For 0<t<1 and M≥1, the derivative bound is C_M t. Integrate by parts in a largest component of nm. At M=6, t=n²s≥1 gives n⁴|p_t(nm)|≤C s |m|^-6; t<1 gives n⁴|p_t(nm)|≤C n^{4−6} t |m|^-6=C s |m|^-6. The m=0 term cancels between phases, so
 |T_n(φ,n²s)−T_n(ψ,n²s)| ≤ Cs, 0<s≤1,
 uniformly n and phases.

For s≥1, set L_n(φ)=n² λ(φ/n)∼|φ|². All other mesh points have n²λ≥c|2πk+φ|²≥cπ² using representatives of k, so
 T_n(φ,n²s)=exp(−s L_n(φ))+O(e^−cs)
 uniformly n,φ. After deleting the nearest-mode exponential from each trace, the remaining difference is O(s) at small s (the deleted difference itself is O(s)) and O(e^−cs) at large s. Thus its s^-1 integral is uniformly bounded and dominated convergence also holds as n→∞ for each fixed pair of phases. Restoring the deleted integrals proves exactly
 log det_λ(φ)/det_λ(ψ)=log[L_n(φ)/L_n(ψ)]+H_n(φ,ψ), |H_n|≤C.
The high-mode ratio extends continuously at φ=0 and stays bounded above and below after this explicit singular factor removal. No absolute critical Fourier sum of |m|^-4 is used.

For the charged ± adjoint spin pairs, evenness of d_D makes their products equal. Relative to reference θ=0 (AP charged mesh φ_ref=π), the total free overlap Pf ratio satisfies
 c δ⁴ ≤ Pf_flat(θ)/Pf_flat(0) ≤ C δ⁴
 uniformly n≥2, in a fixed principal δ-neighborhood of zero, with a positive lower bound on any compact subset away from it. Neutral factors cancel in the ratio. This matches eight soft spin-color zero modes: the Pf quartic zero loses at most one factor δ for an undivided two-slot coefficient. Numerical check (not proof): log[Pf(φ)/Pf(π)]−4logδ at φ=(δ,0,0,0):
 n=4, δ .5,.1,.01: −4.87187,−4.83964,−4.83832;
 n=8: −5.20499,−5.18225,−5.18133;
 n=16: −4.57545,−4.54428,−4.54300;
 n=24: −4.45179,−4.41899,−4.41765.
Uniform bounds follow from heat trace, not these numbers.

## 3. A conditional flat-angle cutoff theorem and why it is not the physical cutoff

Suppose an independently defined flat-toron toy distribution has density h_n(θ) d⁴θ on the four-dimensional charged angle torus, h_n≥0 uniformly bounded, and integrated relative Pf denominator bounded below uniformly. This last condition follows, for example, from a uniform positive h_n mass on a compact set away from δ=0. After weighting by the free Pf ratio, the excluded probability δ<ε is O(ε⁸) (four-dimensional angular volume and δ⁴ Pf); its integrated undivided two-slot K–S numerator, after the physical r^7 scaling, is bounded by
 C[(a/r)^2+(r/d)^4] ε⁷,
 since δ^-1 spin loss leaves ∫₀^ε δ⁶dδ. Thus the normalized toy tree mean has the same artifact bound O((a/r)^2+(r/d)^4), with a uniform conditioning error vanishing as ε→0. The result applies equally to smooth cutoffs replacing the sharp cutoff. No claim is made that the actual semiclassical toron measure has a uniformly bounded density—gauge zero-mode determinants may become singular near θ=0—and no actual interacting toron distribution has been used. In particular AP Pf suppression is near θ≈π in all directions, not the gauge-soft point θ≈0. The latter can require non-Gaussian treatment.

Center symmetry is not a solution: a center flip changes a fundamental Polyakov loop sign but leaves its adjoint holonomy and all adjoint phases unchanged. Averaging over exact center transformations therefore cannot remove this adjoint toron effect. Ratios of local source norms can cancel common multiplicative scales, not the additive covariance artifact. A derivative on the spin leg kills a strictly soft spin mode but changes the local operator into a descendant and might introduce EOM nulls; it is not justified as a replacement for K or J. The safe analytic tool is explicit additive free subtraction in the same specified weak-sector law, not modifying the physical reader.

For the actual interacting path integral, a gauge-invariant symmetric event E defined from Polyakov data has conditional numerator N_E and denominator Z_E. With original Z>0 and η=(Z−Z_E)/Z, the exact comparison is
 N/Z−N_E/Z_E=N_{E^c}/Z−η N_E/Z_E.
Hence a conditional cutoff preserves the physical coefficient only if both η→0 and the omitted *undivided* normalized source coefficient N_{E^c}/Z→0 with suitable bounds; for the projected order-g² matching these errors must even be o(g_R²) in the normalized source units. Exact positivity of empty Pf alone does not bound source minor ratios at singular fields. Neither flat-angle density nor the uniform omitted-source estimate is established in the interacting all-axis AP hierarchy. Retain the actual common gauge law unless these bounds are proved; no physical cutoff is proposed here.

## 4. Hard source subgraphs are uniformly insensitive to a flat twist

For any smooth hard shell multiplier f_Λ(k) with |∂^j f|≤C_j Λ^{s−j}, support volume O(Λ⁴) away from all soft line poles, physical Poisson quadrature gives
 |d^-4 ∑_{k∈(2πZ+φ)/d}f_Λ(k)−∫f_Λ(k)d⁴k/(2π)^4|
 ≤ C_M Λ^{s+4}(dΛ)^−M, M>4.
Proof: integration by parts M times gives |fhat_Λ(dm)|≤C_M Λ^{s+4}(dΛ|m|)^−M; sum m≠0 with harmless phase e^{im·φ}. This remains true on the periodic physical BZ with lattice Fourier coefficients and aliases, by the same derivative estimate and discrete periodization; smooth cutoffs must include all hard complementary patches. Uniformity is in phase, not in unsmoothed zero denominators. In a flat local frame the UV vertices are the usual functions of covariant shifted momenta. At fixed chosen external physical p, use the same nonexceptional subtraction scheme for all angles (external momenta may be interpolated as analytic vertex arguments).

Apply to the primitive one-loop source Taylor remainder of the H4 hard-cluster note: s=−5 after its degree-one subtraction, with factor |p−p_*|². On each shell the error from flat twist against ordinary infinite-volume sum is therefore at most C_M |p−p_*|² Λ^-1 (dΛ)^−M. Sum over Λ≥R (R exceeds all external scales) to get C |p−p_*|² R^-1(dR)^−M uniformly in angle, cutoff. Thus the hard contribution to this renormalized local source normalization is toron-insensitive. This does not settle low momentum loop contributions, the full two-loop insertion forest, or matching to the true interacting gauge law. In particular no angle cutoff or physical continuum alteration is needed for these high shells.

The remaining hard mathematical issue is uniform omitted-sector control and matched low-momentum source coefficients on the actual interacting law (including non-flat configurations), not the existence of a flat free determinant or a center average. No NP coefficient or score.