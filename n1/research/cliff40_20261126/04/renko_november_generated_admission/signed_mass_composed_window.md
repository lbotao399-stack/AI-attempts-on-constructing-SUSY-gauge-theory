# A signed bare-mass window for the actual composed Wilson–Majorana output

Issue #138, task cliff40-04, original Wilson–Majorana route, C15. Research input [PR #274 at d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a). Issue assignee Renko6626; research and internal AI cross-checks by OpenAI Codex. Local handoff under n1/research/cliff40_20261126/04/renko_november_generated_admission. The first missing estimate here is a signed bare-mass radius for the true normalized generated quadratic. The two companion notes address the obstruction to a coupling-independent radius and the explicit finite-torus disk for several independent gauge stages. The input head is intentionally fixed. The two later commits through fbf533e21667b40ece03487841fe71098e02a454 concern the separate scalar-reference and weighted-source workstreams.

## The one-stage theorem

Start from the original bare Wilson action with one adjoint Majorana gluino, temporal antiperiodic seam, and zero incoming source-free interaction \(W=0\). Use the original physical source dictionary. Fix one actual October gauge stage of ratio \(L=3^j,\ j\ge1\), with all \(j\) elementary fermionic blocking kernels at its prescribed incoming field. Take arbitrary compatible finite periods with even terminal checkerboard, nondegenerate adjacent cells, the original patch margins and Branches receipt, positive finite noise strength \(t=\beta p\). Let \(m=-x\). Intersect all real-mass statements with the common original bare interval \( |m|\le1/2592 \) and any tighter prescribed stage admission. Define
\[
 \ell=2(L-1),\quad P=2jL^4(L-1),\quad g=(2P)^{-1},\quad
 C_2=L^{3/2}(\sqrt{j\ell}+\sqrt L+\sqrt\ell),\quad
 d=\{\max(8,4C_2^2)\}^{-1},\quad
 h=\frac{d}{3e^2(1+8t)}.
\]
For \(0\le x<g\) the true zero-source scalar at every real terminal field \(V\) is positive, and
\[
 \operatorname{Re}D_{\rm out}(V,-x)\succeq
       [(1-x/g)h-2Lx]I.                                             \tag{1}
\]
In particular \(r_1=h/(4L+2h/g)\) gives \(\operatorname{Re}D_{\rm out}\succeq hI/2\) and \(\|D_{\rm out}^{-1}\|\le2/h\) throughout \([-r_1,0]\), simultaneously in the compatible volumes and in \(V\). For \(0\le m\le r_1\) the same diagonal and orbit proof uses a nonnegative mass energy and gives at least \(hI\). At fixed \(j,p\), \(r_1\) is of order \(1/\beta\) as \(\beta\) grows. This is an actual two-sided real window. The scalar statement uses absolute normalization dependent on volume. Formula (3) below also gives its relative size.

Prior direct odd-block work proved a signed window by a resolvent comparison. A direct \(L\) block agrees at \(j=1\); for \(j\ge2\) the actual contact is a matrix accumulated at each substep. On a flat field it is \((1-L^{-1})I/2\), already different from \(I/L\). The proof of (1) controls the negative fine energy inside the retained Schur form before the terminal gauge integration.

## Original scalar, sources and energy

At fixed history take \(q=Q_j\cdots Q_1/\sqrt L\), and iterate \(c_0=0,\ c_i=I/3+(Q_i/\sqrt3)c_{i-1}(Q_i/\sqrt3)^T\); write \(c=c_j\). The actual elementary \(Q_i\) use the expanded paths and signed seam. One has \(\|q\|\le1/\sqrt L,\ I/3\preceq c\preceq(1-L^{-1})I/2\). Completing the physical Gaussian while leaving terminal \(\chi\) unintegrated gives
\[
 M_m=D_W(m,U)+q^Tc^{-1}q,\qquad
 f_m=\det(c)^{1/2}\frac{\operatorname{Pf}(C_f M_m)}{\operatorname{Pf} C_f},
 \qquad G_m=c^{-1}-c^{-1}qM_m^{-1}q^Tc^{-1}.                 \tag{2}
\]
With \(w_V\) denoting the original positive gauge factors, full Haar and summed genuine tag likelihoods, the scalar is \(Z_V(m)=\int w_V f_m\). The degree-two term in the negative log of the body-normalized output is \(D_{\rm out}=\int w_Vf_mG_m/Z_V(m)\). This exact extraction uses the unit body and even parity. Higher connected terms are generally present.

The physical left-source terms in the fixed-history exponent are \(+\eta^T F M_m^{-1}q^Tc^{-1}\chi-\eta^TFM_m^{-1}C_f^{-1}F^T\eta/2\). Equivalently insert each original source, including the nonlinear Ward/current and gauge insertions, into the unnormalized Berezin push before any integrated variable is eliminated. This preserves the oriented measure, full dictionary, contractions, coincident insertions, all tags and higher coefficients. At a singular intermediate matrix the latter prescription is the definition. The scalar and gap estimates concern the zero-source body and its retained quadratic. Integrating the terminal fermions is a different operation yielding the signed physical partition after terminal gauge integration.

Write \(E(u)=\sum_\mu\|(T_\mu-1)u\|^2\) with the original unitary transports. The variance of the actual path average in a centered cell, bounded by its squared deviation from the root vector, gives \(\|u\|^2\le\|Q_j\cdots Q_1u\|^2+P E(u)\). Indeed each path has length \(\le\ell\) and any unoriented edge occurs at most \(j\) times along it; there are \(L^4\) endpoints and different cells have disjoint interior edges. The Wilson identity gives \(\operatorname{Re}M_0\succeq gI\) by \(gP=1/2,\ g\le2/L\). Thus \(M_{-x}\) is strictly accretive if \(x<g\). Its skew charge matrix and quaternionic reality make the oriented Pfaffian ratio real. The segment \((1-s)I+sM_{-x}\) stays strictly accretive, its Pfaffian ratio starts at \(1\) and its square is a nonzero determinant. This proves its positive sign on every real history. All noise factors are strictly positive and all tag likelihoods sum to one. In particular \(Z_V(-x)>0\), even when the bare unpinned \(D_W\) has small or vanishing modes.

One can also compare the actual extensive scalar at fixed \(V\). Write \(N_f\) for the number of fine sites. With identical gauge weights at both masses,
\[
 (1-x/g)^{6N_f}Z_V(0)\ \le\ Z_V(-x)\ \le\ Z_V(0).
                                                                    \tag{3}
\]
The history ratio squared is \(\det(I-xM_0^{-1})\). Its minimum singular value bound \(1-x/g\), the original orientation and dimension \(12N_f\) give the lower estimate. On the strictly accretive segment \(\partial_m\log f_m=\frac12\operatorname{Re}\operatorname{Tr}M_m^{-1}\ge0\), using \(\operatorname{Re}M_m^{-1}=M_m^{-*}(\operatorname{Re}M_m)M_m^{-1}\). Integration gives the upper estimate.

For any complex terminal test vector \(v\), set
\[
 u=M_{-x}^{-1}q^Tc^{-1}v,\quad s=\|c^{-1/2}(v-qu)\|,\quad y=s^2+E(u)/2.
\]
Multiplying \(D_Wu=q^Tc^{-1}(v-qu)\) by \(u^*\) gives
\(\operatorname{Re}\langle v,G_{-x}v\rangle=y-x\|u\|^2\).
The path inequality above and \(c\preceq I/2\) yield
\[
 \|u\|^2\le L\|qu\|^2+P E
 \le 2L\|v\|^2+Ls^2+P E
 \le 2L\|v\|^2+y/g .
\]
Hence the Hermitian matrix \(H=\operatorname{Re}G_{-x}+2LxI\) satisfies
\(v^*Hv\ge(1-x/g)y\) for every \(v\). This shift by a multiple of the identity will be subtracted after integrating the original law.

## The diagonal floor and the final orbit

Take \(v\) supported at \(X\) and choose a distinct adjacent cell \(Y\). The inequality \(y\ge d\|v_X\|^2\) holds for **every fine vector** \(u\). Move the AP cut to a cell boundary with matched coarse/fine rephasings. The actual mean in \(Y\) differs from \(L^{3/2}u_{r_Y}\) by at most \(L^{3/2}\sqrt{j\ell E}\), using the same path count, where \(r_Y\) is its fine root. Since \(v_Y=0\), \(\|q_Yu\|\le s\). Across an adjacent root path, the norms differ by at most \(\sqrt{L E}\). At \(X\), the total absolute mean weight is \(L^{3/2}\); every endpoint norm is bounded by \(\|u_{r_X}\|+\sqrt{\ell E}\) along a simple in-cell path. Thus \(\|v_X\|\le2s+C_2\sqrt E\); squaring gives the claimed \(d\). Each estimate includes the original seam sign, which has unit modulus. We have \(H\succeq0\) and \(H_{XX}\succeq(1-x/g)dI\) pointwise in each compact history.

Insert one independent Haar \(g_X\in SU(2)\) per terminal root and extend it over its fine cell, using changes of variables in both numerator and denominator. All tag likelihoods, the bare gauge action, \(c\)'s determinant and the oriented \(f_{-x}\) are invariant. The history matrix \(H\) transforms by unitary terminal conjugation. With \(V\) fixed the orbit density conditional on the reference history is proportional to \(\prod_{b=XY}\exp[t\,\mathrm{tr}(V_b g_Y P_b^{-1}g_X^{-1})/2]\), where \(P_b\) is the original prediction at the actual tag. Zero-probability tags remain in the sum. On either checkerboard class, conditioning on its complement leaves independent site rotations with single-site densities on \(S^3\) proportional to \(\exp(\kappa a_0)\), up to translation, \(0\le\kappa\le8t\). For \(z_X=\mathrm{Ad}(g_X)^{-1}v_X\) the spin-spectator variance is \((1-b_\kappa^2)\|v_X\|^2\), \(b_\kappa=(4\mathbb E a_0^2-1)/3\). The elementary sphere bound is \(1-b_\kappa^2\ge 2/[3e^2(1+\kappa)]\). For \(\kappa\le1\) the tilted density is bounded below by \(e^{-2}\) times the Haar density; for \(\kappa\ge1\) integration by parts gives \(\kappa\mathbb E(1-a_0^2)=3\mathbb E a_0\), and \(\mathbb E_\kappa a_0\ge\mathbb E_1 a_0\ge1/(4e)\). Use \(1-b_\kappa^2\ge(8/9)\mathbb E(1-a_0^2)\).

In the quadratic form \(z^*Hz\) the conditional mean contributes nonnegatively; conditional centered cross-site terms vanish. The diagonal floor and variance lower bound apply to each site of the selected class, irrespective of the reference history. Sum the two inequalities and divide by two. This yields \(\mathbb E_{V,-x}H\succeq (1-x/g)hI\). Subtract \(2LxI\) to obtain (1). The posterior throughout is the original normalized signed-mass posterior, positive here by the Pfaffian argument. No comparison of posteriors at different masses is needed for (1).

## Source record, verification and scope

Paths below refer to lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory unless indicated. Full pins and specific inputs are supplied to distinguish this extension from earlier one-step results.

- cfdabc5d342474f46eaf425c24367afaa7c2d2e3, n1/research/october_recovery_20261125/ROUTE.md §§0–1 (including line 52); 72cd7b4a952082f23555239bfa7ea9eef3b4bca4, n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md (1),(5),(8)–(10); dcca26f87e9dd50114da3be53f0aa06591ec14cc, n1/research/cliff40_20261126/01/composed_kernel_and_gap.md lines 17–92, 122–213. Physical mean, matrix contact, fine energy and oriented source push.
- f01793f6d1f7635210d5a1b0de8629b5596e675c, n1/research/october_route_20261125/w1_body_soul/README.md, R.0 and S.9, lines 23–31,158–160. 82be13a88f2fc0b8f30fa39f2201da0fc538b63f, n1/research/stage30_20261124/wilson/ward/current_and_ward.md (1)–(5), physical action, sources and orientation.
- e4839f6c9cc57e21d0992fafc54f5c765ddc9d18, n1/research/cliff40_20261126/09/all_v_orbit_quadratic_gap.md lines 9–62. The existing direct odd-\(L\) theorem includes a signed resolvent reserve. At d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a in this directory, actual_massive_history_tube.md lines 18–55 (“Signed scalar and quadratic”), actual_two_step_massless_orbit_gap.md §§4–5, and massless_all_finite_calendar_orbit_gap_extension.md §§1,3–5 establish the original normalizations, diagonal geometry and the all-calendar massless starting point.
- yang-mills-group/OpenAI-YM-20261028 at 3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean lines 36–79, 123–155, definitions prediction, likelihood, noise, density, push, and theorems chosen, noise_mass; YM/Branch/Covariant.lean lines 13–67, prediction_channel, mass_channel, noise_channel, channel, covary.
- The November donor yang-mills-group/OpenAI-QCD-20261104 at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, proof/YM/QCD/Flume/Bow.lean lines 19–33, YM.QCD.Flume.Plan.ballad and passport, requires a ranked real-part floor for every Train/momentum/axis and an admitted positive scale. Its proof chooses \(\mu=\min(b/2,1/3)\) from new_law and ranking. The bounds proved here apply to the original recipient's integrated operator; donor support, weighted jets, scale changes and the remaining C15 acceptance require additional estimates.
- Issue contract [#138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/138), frozen catalog b1ad828db63243a62941cc7416fe970710ffc654, n1/milestones/catalog.md, C15. AGENTS.md, n1/AGENTS.md, NOVEMBER-CONSTRUCTION-PRIORITY.md, COORDINATION.md, CONTRIBUTING.md and the live issue/PR handoff were read. The four top-level governance files matched observed main 2bc49aaff6fcbe8e9540c05a3938772989327073 byte for byte.

See signed_mass_twisted_zero.md for the genuine conditional Schur zero, and signed_mass_finite_calendar_disk.md for the many-stage finite-volume theorem. Supporting Lean declarations, actual compiler, commands, hashes and proof boundaries are recorded in signed_mass_checks.txt and the ZIP manifest. All analytic statements about Haar integration, Pfaffian orientation, symmetries and the full physical push are hand proofs. The multistage question at fixed couplings and growing volume remains open.

