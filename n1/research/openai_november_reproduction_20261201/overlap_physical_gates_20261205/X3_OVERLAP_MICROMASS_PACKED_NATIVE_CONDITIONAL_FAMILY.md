# Native C14 micro-mass bound with quadratically many released links

Let D0 be the free adjoint overlap with the original antiperiodic temporal boundary and fixed free kernel mass in the one-species interior (the pinned m_W=1 case suffices). Let V=N^4. Let P=Q_b^*Q_b be the genuine fixed-rank terminal projection, t=(bc_b)^-1 with b comparable to N. Preserve P as the actual, potentially U-dependent source; only its projection identity and fixed rank are used. D_m=m+(1-m)D. Let Z_t(m) have the original AP gauge weight, raw Pfaffian of C(D_m+tP), and original c_b factor.

**Conditional theorem.** Fix an exterior admitting a representative whose links lie within δ/N of the free links. Release a set S of mutually distance R≥c sqrt(N) links across the torus, in all four coordinates. Every released link ranges over a fixed radius δ neighborhood of the identity (no shrinkage with N, full SU(2) angular directions). There may be c' N² released links. For sufficiently small fixed δ, uniformly over all of these mixed configurations, all P as above, and m=κ/N² with κ bounded nonnegative,
[
 1\le p(D_m+tP)/p(D+tP)\le C_\kappa.
]
In particular the same inequality holds for the restricted exact conditional ratio with the actual nonconstant Wilson density, original admissibility cut, and exact C14 Pfaffian, for *every* such exterior. Haar on released cap links is integrated with no independence assumption under the tilted law; variations can be genuinely non-Abelian. The outer tube is open with positive Haar measure at each N (and can be gauge saturated). This does not estimate its ambient probability, or the unrestricted ratio.

**Proof of packed inverse control.** Norms and distances use the finite AP torus. Free Fourier eigenvalues give ||D0^-1||≤CN, ||D0^-1||_HS≤CN² and
[
 |[(D_0^{-1})^*D_0^{-1}](x,y)|\le C(1+d(x,y))^{-2}.
]
For completeness, the last kernel is a smooth periodic matrix multiplier away from the single cone p=0 and has derivative bounds C_α |p|^{-2-|α|} there. Use smooth dyadic annuli at scale q≥c/N and absorb the bounded-point innermost piece. Summation by parts using mesh differences 2π/N yields annulus bound C_k q²(1+q d)^−k (use the coordinate with largest torus displacement and the AP phase, which has the same mesh-shift summation identity). Sum to obtain the claim; free color and finite spin only change constants. The HS bound follows from summing |p|^-2 over the shifted four-dimensional mesh, and the AP min momentum gives the operator bound.

First freeze all unmarked links exactly at the identity, retaining arbitrary released marks. The adjoint Wilson Hermitian kernel differs from H0 by E*AE, where E selects the two endpoints (with spin/color and multiplicities), ||A||≤Cδ and ||E||≤C. Both kernels remain uniformly gapped from the free gap; their imaginary-axis resolvents satisfy uniform kernel bound C(1+|s|)^-1 exp(−c d), by exponential conjugation of their fixed-range kernels and the real gap. The sign integral yields, up to the fixed chiral multiplier,
[
 D-D_0=-\frac{\gamma_5}{2\pi}\int_{\mathbb R}(H-is)^{-1}E^* A E(H_0-is)^{-1}ds .
]
To estimate left multiplication by D0^-1, the Gram of columns of D0^-1 γ5(H-is)^-1 E* is bounded entrywise by C(1+|s|)^-2(1+d(e,e'))^-2 using convolution of the two exponential envelopes with the above inverse-square kernel (fixed γ5 commutes with the free scalar D0*D0; alternatively insert it inside the Gram). Packing in dyadic shells bounds the Gram row sum by C(1+|s|)^-2(1+N²/R⁴). Thus ||D0^-1(D-D0)||≤Cδ. Finally allowing all spectator links their δ/N deviations changes H by O(δ/N) in operator norm (row degree fixed); gapped resolvent sign integral gives the same estimate for D, and left multiplication by D0^-1 costs at most CN. Neumann inversion gives both ||D^-1||≤CN and ||D^-1||_HS≤CN² on the full mixed family. Choose δ also below the uniform local admissibility radius: every plaquette is then allowed.

**Keep the original source.** Accretivity Re(D^-1)=I and Woodbury give
[
 F^{-1}=D^{-1}-tD^{-1}Q_b^*(I+tQ_bD^{-1}Q_b^*)^{-1}Q_bD^{-1},\quad F=D+tP .
]
The middle inverse norm is ≤1, so fixed rank and t≤C/N yield ||F^-1||≤CN and ||F^-1||_HS≤CN². The exact GW square reads Re F^-1=B^-1+C_t, B=I+tP, where
[
 C_t=t(1+t)(PF^{-1}-P/(1+t))^*(PF^{-1}-P/(1+t))\succeq0 .
]
Hence Tr C_t≤CN. There is exact cancellation of the extensive linear hard pressure: Re Tr F^-1(I-D)=Re Tr(F^-1 B-I)=Tr(B C_t)≤CN. Set L=m F^-1(I-D). Its norm is O(κ/N), its HS norm is O(κ), and ReTr L=O(κ/N). Thus, for large N,
[
 \log\frac{p(D_m+tP)}{p(D+tP)}
 =\frac12\Re\Tr\log(I+L)\le C(\kappa/N+\kappa^2).
]
Indeed |Tr L^j|≤||L||_HS² ||L||^{j−2} for j≥2. The original phase is positive by accretivity and nonvanishing on the mass path; lower log≥0 follows from the exact positive physical mass polynomial (or Re[B^{1/2}F^-1B^{1/2}−I]≥0 and det singular values ≥1). This uses no pure-Wilson normalization change. More sharply the top-law rank bridge on this family is ≤C/W_N (r+t^-1 Tr C_t)≤CN²/W_N, so even a spatial rather than spacetime spread suffices for this rank term in the screened family. It does not bound the orthogonal bridge or prove any X3 acceptance gate.

**What is still missing.** An ambient version needs a probabilistic replacement for packed small marks on a near-flat exterior (e.g. a true square-kernel estimate on dressed donor columns after coarse cancellation). The flat-exterior tube thickness δ/N is a proof convenience, not an estimate of typicality at β_N=4 log N. Integrating this result over certified exterior caps is legitimate; comparing their absolute probability to all configurations is a separate problem.

## Thermal-width sheets (same proof, less rigid support)
The only geometric input is the row potential W(S)=sup_e sum_{e' in S} (1+d(e,e'))^-2 (with bounded endpoint multiplicity). The bound is C δ_mark sqrt(W(S))+C δ_ext, with no use of mutual distance beyond that estimate. For released bonds lying in any fixed number of coordinate two-tori of the four-torus, shells count O(r²), so W(S)=O(log N) and **all O(N²) released bonds may vary at their true thermal scale δ/sqrt(1+log N)**, including immediately adjacent bonds and noncommuting axes. Their Wilson measures do not factor (neighboring plaquettes couple them), and this theorem retains precisely that coupling. A one-dimensional released line allows fixed-width marks because W(S)=O(1). More generally bounded union of layers can be treated by direct row-potential estimates. The spectator exterior condition still applies; there is no claim about its mass under the unrestricted law.
