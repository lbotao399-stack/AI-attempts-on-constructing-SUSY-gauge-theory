# R131: genuine two-time magnetic cross, complete pure gauge cubic Ward residue

D06 Issue #300 / PR #303; Renko6626, native Dot author, independent review required. Input R130 head 6dff529512e8dc663745c74a5ca84b32e251d65b, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Strict inner negative subpole, all AP, equal even periods, β=4 log N, original signed normalization, fixed selected mass or centered before averaging. No Codex. This improves the previously local-only estimates of two actual pure gauge remainders; no new route, G or score claim.

**Claim.** The literal magnetic two-time cross
(m_{ij}(x)=\langle f_{ij}(x),T_\tau f_{ij}(x)\rangle), (i,j) distinct spatial, has actual hard-clock (fixed (z=2-2\cos u\ge c>0)) soft-transverse integrated self bound (O(\operatorname{poly}(\beta)W^3)) for (W\ge c/N). It is a real two-cut-side source, not a site multiplier or independent equal-clock copy. This supplies the complete odd projected **nondivergent** (g^{-2}C_\tau) of R128/R129 at strict DC weight (O(\operatorname{poly}(\beta)W^3)), and the even projected cubic-plus current (g^{-2}R_{\rm cub}) of R130 at hard (W^3). Its external time difference costs (O(\operatorname{poly}(\beta)W^3)) in the weighted middle norm, (O(\operatorname{poly}(\beta)W^{5-2\alpha})) on (h\ge W^\alpha). These are the old quadratic-level budgets, NOT the required sharper physical low-band (W^{3+\gamma}). The one-chord Majorana residual remains unpaid.

## 1. Literal source; inverse electric conjugation only of degree-one coordinates

Use actual (C=vF_\kappa=JJ^*,\ k=K^{1/2}, X=kCk,T=J^*KJ,Y=J^*k). At the marked temporal cut choose temporal gauge (one vacant seam elsewhere). Write (M_a(U)=f_{ij}(U)^a) using R128 (\langle A,B\rangle=-2\operatorname{Tr}AB); a real multilinear polynomial of the four stored spatial link quaternion coordinates. A reversed link is quaternion conjugation, still linear. The four links are distinct on large compatible tori. The literal kernel replaces K by (\sum_a M_a K M_a), with full color contraction **before** the physical trace. Its true midpoint selfadjoint mark and raw representation are
$$
Z=k^{-1}\sum_a M_a K M_a k^{-1},\qquad V=k^{-1} Z k=\sum_a K^{-1}M_a K M_a.
$$
All conjugations first on the finite PW polynomial core. M scalar and the heat kernel factor over raw stored links; neither Fock nor rational path multipliers enter an inverse electric operator.

On one link identify SU(2) with the unit sphere in \(\mathbb R^4\), write K(g,h)=e^{βg\cdot h} and (M(h)=h_\alpha), (b=K^{-1}(\partial_\beta K)), the actual central trace multiplier. The tangent formula
(g_\alpha=h_\alpha(g\cdot h)+\nabla_h M\cdot\nabla_h(g\cdot h))
plus Haar IBP and (\Delta_{S^3}M=-3M) give the exact raw identities
$$
 M K=K b M+\beta^{-1}K(3M-\nabla M\cdot\nabla),\qquad
 K^{-1} M K=b M+\beta^{-1}(3M-\nabla M\cdot\nabla).
$$
Taking adjoints gives (K M K^{-1}=M b+\beta^{-1}\nabla M\cdot\nabla). Here appearing gradients use the standard unit sphere metric, not generators normalized to -iσ/2; their fixed conversion is harmless. On the core, inverse K is legal since degree-one coordinates have single-step spin bandwidth and b has polynomial spin growth. The kernel identity itself avoids applying K inverse to a nonpolynomial multiplier. Expand each plaquette monomial over the four distinct links independently, and multiply by the second M_a. Thus V is a finite sum of central words ((\prod_{e\in I}b_e)D M') with fixed coefficients, fixed local polynomial multiplication (M'), bounded-order raw left/right derivatives D and one b per chosen distinct edge. Rewrite \(\nabla M\cdot\nabla\) with sphere coordinate coefficients and a fixed invariant generator frame; Leibniz moves polynomial factors wherever needed. In particular all b factors can be kept on the same side of coefficient multiplications, because b and derivatives commute and the one-link expression already has b left of all same-link multipliers. Exact SU(2) left/right coordinate rotations are equivariant; each edge selection is covariant in its coordinate index. Joint angular cuts below preserve this covariance, and the color contraction at the two times is complete. If desired Haar average the entire coefficient over the finite endpoint gauge multiplet, which has norm-cost one and does not change V or its expansion.

## 2. Angular truncation pays both actual commutator rows

Use reviewed joint DtN theorem R119 shift_dtn119.md 9157e3e23e51341b698f4d8486f44fcd1611127d and review 8430e551ce7a405d744f5219973a09b802d77619, equations (4)-(7). Expand (b_e=b_0+(b_e-b_0)), then split each resulting joint central jump product by (sum_e u_e\le .43) (u_e chord), defining V=V_n+V_f. On each near integral pair inversions independently (domain invariant), using
$$
1-\tfrac12(R_{\exp(\theta L)}+R_{\exp(-\theta L)})
=-\tfrac12\int_{-\theta}^{\theta}(\theta-|t|)R_{\exp(tL)}D_L^2\,dt .
$$
Every integration is on distinct links; the shifted base chord is no greater than original. There are at most four jumps and boundedly many derivatives, coefficient rotations of fixed degree. Hence R119 actual weighted complex-shift bound (4) and derivative Cauchy (5), with fixed total order, pay all local relative thermal norms of
$$
a_x=J^{-1}V_{n,x}J,\quad a_x^*=J^* V_{n,x}^*J^{-*}.
$$
In detail, on the ancillary Cauchy radii (r=\xi\beta^{-1/2}) the rotated coefficients are bounded by a fixed constant; (5) costs a polynomial in β times (e^{.91\beta\sum u_e}). The additional two derivatives from each paired jump produce θ² and R119 §4 gives the integrated (C\beta^{-2}) per jump at that exponent. All relative norms, including adjoints (using adjoint-relative orientation of (4)), are genuine original T thermal forms. No sup norm of a relative magnetic ratio.

At the midpoint (b_x=kV_{n,x}k^{-1}) and its adjoint are fixed support, local finite spin bandwidth, polynomial spin growth (near central jump spectral bound from the same inversion pairing, or subtract far from full). The actual R113 fixed local Casimir moments and half-conjugation neighboring Bessel ratio bound, with R117 mixed Abel if needed, pay both individual squared norms by polyβ. The far operator has the same local raw structure but R119 (7) provides factor (e^{-.4085\beta}) on each spin block with extra fixed spin degrees. The bounded bandwidth and true same local polynomial moment argument therefore pay the midpoint far and its adjoint squared norms by (O(\operatorname{poly}(\beta)e^{-.817\beta})). These are local forms, not uniform operator norms. At fixed volume the polynomial spin weights ensure the same smooth-domain extension used in R116.

For the midpoint commutators, different anchors with disjoint raw support commute exactly. Near anchor pairs are bounded by local squared norms and CS. For site commutators, use the actual separated-anchor commutator argument of R119 long_dtn119.md 695a471e40be959e60c88169d28be7bff888f664 §3, independently reviewed 90360132c86ac2588e8575745026997159840701, on its **fixed degree and fixed length** case (no high-high issue): it is a raw shift/derivative relative norm argument independent of transported-path origin. To spell out applicability, move both anchor derivative words into ordered ancillary shift parameters, with real shifts first. At disjoint spatial plaquette neighborhoods the two scalar magnetic relative factors commute and are unchanged by remote real rotations. Complete even Fock relative matrix products differ only by their commutator and the two remote coefficient variations; each is absolutely bounded by (C e^{C\sum(\theta+r)}e^{-cd(x,y)}) on the local complex Cauchy circles. This is R119's designated-hop local-approximant bound for true J_F logarithmic derivative, integrated along bounded total displacement (also R115 trace_dtn_row115 §2); no size-dependent J sup. Our multipliers are scalar coordinate polynomials on fixed support, unchanged by the other cluster, and their derivatives cost only a fixed polynomial. Move the x shift to the left wavefunction by real Haar change of variables, leaving y shift on the right. The two scalar squared weights then belong separately to the x and y shifted wavefunctions exactly as R119 §3; extend the scalar form in ordered Cauchy variables, with reflected conjugated bra, and apply CS *separately* to the two genuine (4) weighted norms. Derivatives on the matrix differences preserve exponential decay by Cauchy, not by differentiating an unspecified local approximant. Inversion pairing and the two independent R119 θ² integrals finish a bound (C\operatorname{poly}(\beta)e^{-cd}). Nearby anchors use the previously obtained local norms. Thus for real profile φ both commutator expectations have absolute bound (\operatorname{poly}(\beta)\|\phi\|_2^2), uniformly volume. We use only the actual R119 near shift calculus and separated row, not that paper's long tuple summation for unbounded degrees.

## 3. Bridge gives a midpoint hard supplier; restore literal contacts

Apply R116 hessian_candidate116.md 08adb4dee4839c4e14df91edc954df05e4445e87 Eq.(C) on the matched true eigenbridge. For q=λ_j/λ_i<1 and b=sum φ_x b_x, a=sum φ_x a_x, (a_{ij}=\sqrt q\,b_{ij}). Thus
$$
\nu_X([b,b^*])-\nu_T([a,a^*])=
\sum_{λ_i>λ_j}p_i(1-q^N)(1-q)
 (|b_{ij}|^2+q^{-1}|b_{ji}|^2)\ge0.
$$
The original R116 theorem uses the site Hermitian part; here use **midpoint** (b+b^*), whose pair squared magnitude is likewise ≤(2(|b_{ij}|^2+q^{-1}|b_{ji}|^2)). The true paired hard clock (F_u(q)=(1-q^N)(1-q^2)/((1-q)^2+qz)\le C_c(1-q^N)(1-q)) proves the per-profile hard bound for the midpoint symmetrized near source. Exact Z selfadjoint gives (Z=(b_n+b_n^*)/2+(b_f+b_f^*)/2); positivity splits their hard self-symbols. Midpoint far self is bounded by polyβ times local squared norms after spatial Parseval (full transverse), O(polyβ N^-3.268), enough for W³. Near |p|≤CW contributes W³ polyβ using normalized real sine/cosine profiles. Both arcs and centered ties retained; ties vanish at hard nodes.

Literal contacts: for each actual mark the two color components multiply the two adjacent C-site slices via the true modified electric kernel; chronological X midpoint products reproduce two such insertions on different cuts, even if adjacent and sharing a C slice, because the scalar position multipliers commute with C and do not change the Fock kernel. A vacant seam elsewhere carries original AP and Gauss, not a separate projector of colored factors. Same cut, disjoint raw plaquette supports: K tensorizes, so the joint kernel equals the product of the two midpoint marks with the outer K halves restored. Overlapping same-cut supports have bounded finite raw roster; literal bounded gauge-history marks have bounded absolute moment in the original admitted signed normalization; operator moments are polyβ by the full midpoint form above. Their discrepancy is a finite spatial row polyβ, not zero by decree. The R78 actual positive gauge-history comparison and summable contact prescription (R115 trace_dtn_row115, R130 ward_middle130) restores the original real covariance and combines all real mark translates by PSD. The magnetic cross itself is even under geometric reflection about the marked bond center: the two adjacent magnetic factors interchange and the temporal transport is inverted, and the scalar inner product is symmetric. This includes time reflection, even/odd combinations and fixed half-cell center. This proves the stated physical hard cross budget.

## 4. Consequence for the genuine E14 cubic, not merely an intrinsic local estimate

R128 ward_gauge128.md 55de38e35ac8f1ea633fcd4afc45dbee282cc203 Eq.(4) says
$$
\sum_{k,r}\langle f_{kr},D_k A_{\tau r}\rangle
=\tfrac14\Delta^-_\tau\sum_{k,r}\langle f_{kr},T_\tau f_{kr}\rangle+C_\tau/2.
$$
Here k=τ terms are exactly \(\tfrac12\Delta_\tau^-\sum_i\langle f_{\tau i},T_\tau f_{\tau i}\rangle\), cancelling the electric part of the ordered double sum since both orientations contribute equally. r=τ terms on the left vanish. The spatial terms obey R128's exact product rule
(-2\langle A_{\tau i}, B_{ki}\rangle
=\langle f_{ki},D_k A_{\tau i}\rangle-\Delta_k^-\langle T_k A_{\tau i},f_{ki}\rangle).
The actual Wilson spatial-only force is (X_i S_W^{sp}=-2\sum_{k\ sp}B_{ki}). Hence the exact pointwise identity with chronological shifts:
$$
\frac{C_\tau}{2g^2}
=\frac1{g^2}\sum_{k,i\ sp}\Delta_k^-\langle T_k A_{\tau i},f_{ki}\rangle
 +\sum_{i\ sp}\langle A_{\tau i},X_i S_W^{sp}/g^2\rangle
 -\frac1{2g^2}\Delta_\tau^-\sum_{i<j\ sp}m_{ij}.
$$
No fermion force here, and no divided Pfaffian. This does *not* assert C_tau is a bare total divergence. The first two terms have one electric ratio and one fixed spatial polynomial at its corresponding endpoint (A=(future+past)/2); precisely the R130 ward_middle130.md b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f §§1–2 bounded-stencil paid class. The third is the new actual hard supplier. Thus the odd projection of complete C_tau has hard W³, and R126 clock126.md aad9083e3743290b66cdbf5f28c00be2fcf77dfd hard-to-soft for real odd marks gives the strict DC bound, **with actual negative-clock seam and ties**, in bounded-h R127 norm. It replaces R129 local β^-1 pair cost but not the final sharper physical W budget.

R130 ward_second_score130.md 9162b6e81279cf8e0eb2839332e5d56167f87305 Eq.(4) gives (R_{cub}=\frac14\sum_{i<j}(|Q_{ij}|^2-|f_{ij}-T_\tau f_{ij}|^2)). The latter square equals (|f_{ij}|^2+|T_\tau f_{ij}|^2-2m_{ij}), true adjoint transport isometric. Same-cut Q² already paid by R130, spatial |f|² by R113, cross now paid. Apply the actual even hard pivot of R127 ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be exactly as R130 §3: \(\int h^2 dD_{R_{cub}/g^2}\le\operatorname{poly}(\beta)W^3\). External Δ_tau annihilates ties and gains h below H0, with K_W(h)≤C W²/(W²+h²) giving the budgets stated above. No W^{3+γ} for h∼W, no new actual Majorana tangent bound, no full angular/H3 or D06 proof. Genuine physical estimate of pure gauge sources, no postulated continuum field or comparators.

## Validation status
Author exact Python replay passed 10 pinned source blobs, 81 original local C_tau identities with independent spatial link-force differentiation, 243 actual quaternion cubic-current squared identities, 196 sphere tangent identities, 1764 exact paired spectral budgets, 16 true shared-site/disjoint-cut finite kernel identities; also replays original R128 exact quaternion fixtures. Analytical inputs and literal contact audit require independent review.

Strict Lean 4.36/mathlib author replay `lake env lean -t0 -DwarningAsError=true WardMagneticCut131.lean` passed all eight finite declarations, axioms only propext, Classical.choice, Quot.sound (no sorryAx). Finite tangent projection, adjoint Haar coefficient, exact eigenbridge pair, midpoint/clock hard inequalities, Ward elimination, cube-current square and physical tail exponent; no pretense that Lean proves the physical transfer, analytic DtN estimate or R119 relative matrix locality.
