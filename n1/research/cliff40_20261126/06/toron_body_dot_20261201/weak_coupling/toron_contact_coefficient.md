# Exact nonconstant flat-holonomy coefficient of the physical first-shell body

Input #253 at `9b1710adfe114f536021ab803ba76a927d679cf0`, scientific derivation `28f4b9e8ac60809c3edecb7eb93916859aede0e8`: `shaoyang_p10_startup_shell.md`, Section 3, equation \(7\). Take the literal ratio-three bare body
\[
W=3^{-6V_c}\operatorname{Pf}(C_f M)/\operatorname{Pf}(C_f),\quad
M=D_W(m)+Q^TQ
\]
at \(N=6\) in all four directions and \(m=1/2592>0\). This is a finite test of that shell, not a claim of an admitted October Calendar ratio or a replacement for the \(N\ge36\) B08 range. Retained and original-source variables are set to zero to extract the pressure body, not discarded from the input polynomial.

Put \(U_0=\mathrm{diag}(e^{it/2},e^{-it/2})\) identically, with every spatial link the identity. Set the temporal seam at a centered-cell boundary (e.g. from time 4 to 5 when centers are 0 and 3). In a second family multiply every temporal link on that seam by \(i\sigma_3\). Both sets are flat; the temporal holonomy differs in their charged adjoint lines. The imposed **fermion** thermal sign is antiperiodic in both families; the extra **gauge** holonomy multiplies the two charged seam transports by \(-1\), converting their total transport from antiperiodic to periodic. This is not a gauge-equivalent shift: the adjoint holonomy eigenvalues at \(t=0\) are \(1,1,1\) and \(1,-1,-1\). The gauge seam is outside every internal cell path. Its only effect in the charged-sector Fourier calculation is the boundary condition of the fine operator and the induced coarse aliases.

## Actual block diagonalization

For one complex charged color, take fine lattice momentum \(p_0=2\pi(n+\epsilon/2)/N\) with \(\epsilon=1\) on the original seam and \(\epsilon=0\) with the extra holonomy. Spatial momenta are periodic. In the positively charged line replace \(p_0\) by \(p_0+t\); the other line uses \(-t\). Write \(a=4+m-\sum_\mu\cos p_\mu\), \(b_\mu=\sin p_\mu\), with shifted momentum understood. The Wilson symbol is \(a+i\gamma\cdot b\), with determinant \((a^2+b^2)^2\). Its inverse is \((a-i\gamma\cdot b)/(a^2+b^2)\). Spin trace and Clifford algebra fix these formulas; no scalar-spin surrogate is taken.

On a cell all parallel shortest orders agree on these flat fields, so the exact normalized average uses all \(3^4\) offsets \({-1,0,1}^4\). For each coarse momentum label the fine aliases run over \(n_\mu=q_\mu+(N/3)j_\mu\), \(0\le j_\mu<3\). The Fourier symbol of \(Q(p)\) from the two unitary site Fourier transforms is \(3^{-4}\prod_\mu(1+2\cos p_\mu)\). Thus \(Q^TQ\) on each alias block is rank one in alias labels, tensored with the four-dimensional spin identity. With \(w(p)=3^{-8}\prod_\mu(1+2\cos p_\mu)^2\) and
\[
(s_0,s)=\sum_{p\in\mathrm{alias}}\frac{w(p)}{a^2+b^2}(a,b),
\]
the determinant lemma gives the exact one-color Dirac determinant \(D_\epsilon(t)\) as the product of each fine \((a^2+b^2)^2\) and each coarse \(((1+s_0)^2+s^2)^2\). Transpose in position space becomes adjoint on complex Fourier modes for real configurations, giving the displayed \(|Q(p)|^2\); the resulting trigonometric expression supplies the real analytic jet. The contact is `Q^T Q`, with no additional coefficient: at \(L=3\) the composed #157 contact \(c_3=(1-1/3)I/2=I/3\) gives \(L^{-1}c_3^{-1}=I\) exactly.

## Pfaffian, rationality and finite result

Each thermal family uses the original \(C_f\) and orientation, with \((\operatorname{Pf}(C_fM)/\operatorname{Pf}(C_f))^2=\det M\). The uniform bare gap and the same positive-mass homotopy of #253 fix the ratio as positive (at sufficiently large positive mass the leading term is (m^{6V_f}>0)). The neutral color is unchanged. Reflection of the entire charged alias set yields \(D_\epsilon(-t)=D_\epsilon(t)\); the two charged colors therefore multiply to \(D_\epsilon(t)^2\), and the positive Pfaffian square root leaves **one** charged Dirac determinant times the same neutral factor. In particular,
\[
\partial_t^2\log W_\epsilon(0)=D_\epsilon''(0)/D_\epsilon(0),\qquad
W_{0}(0)/W_{1}(0)=D_0(0)/D_1(0).
\]
The contact normalizer \(3^{-6V_c}\) affects neither rowwise Hessian nor this ratio.

These derivatives and ratios are rational. One proof uses position space: the temporal charged links and their first two derivatives at zero have entries in \(\mathbb{Q}(i)\), indeed in real adjoint coordinates those jets have integer entries. The exact flat-offset path averages and rational mass preserve \(\mathbb{Q}(i)\). Choose Euclidean Clifford matrices in \(\mathbb{Q}(i)\); complex conjugation of their representation is related to the original by a similarity (both are the unique irreducible complex representation of (Cl_4(\mathbb C)\cong\operatorname{Mat}_4(\mathbb C))). Equivalently the explicit Fourier products are positive real for real \(t\). Thus the one-color determinant jet lies in the rational subfield. The Fourier reduction works in the extension \(\mathbb{Q}(\zeta_{12})\), but the final values are those same rationals. All four primes admit the needed roots of 1 and avoid every checked inverse denominator, including final \(D_\epsilon(0)\). Each nonzero modular reduction proves nonzero for its rational target without reconstructing vastly larger numerator and denominator.

| Prime | \(D_0(0)\) | \(D_1(0)\) | \(D_0(0)/D_1(0)\) | \(\partial_t^2\log W_0\) | \(\partial_t^2\log W_1\) |
|---:|---:|---:|---:|---:|---:|
| 1201 | 225 | 548 | 682 | 934 | 546 |
| 2089 | 1215 | 911 | 742 | 507 | 1685 |
| 4297 | 1696 | 1906 | 2837 | 2199 | 4064 |
| 87481 | 4630 | 51504 | 24340 | 56366 | 25720 |

Replay `python lattice-rg/verify_toron_hessian.py`. The two implementations extract zeroth order separately; the jet verifier checks the first-order zero and normalized second-order nonzero in both orientations, plus a nonzero orientation difference. The modular witnesses do not establish the real signs of the Hessians.

## Relation to the physical three-mark problem

The Wilson plaquette action is identically zero along these families, while the charged shell log-body Hessian is nonzero and sensitive to the seam holonomy. Hence the exact `log W` inserted into the joint connected correction of the same shell is neither a field-independent normalization nor an exact action-plaquette function. This is a pointwise physical body calculation. It does not give the Haar-and-tagged average \(\kappa_\eta(Y,Y,\log W)\), nor prove that its covariance with the stripe cannot vanish after integration. It is consistent for normalized expectations to lose the constant part of `log W`; a connection between the stripe and the nonconstant toron Hessian requires a weak-coupling joint law, keeping the other fine-field and tag modes. No original pressure-surplus or score gate closes here.

## Literal composed \(L=9\) follow-up and distinctions

Pin #157 at \(\texttt{dcca26f87e9dd50114da3be53f0aa06591ec14cc}\), file \(\texttt{n1/research/cliff40\_20261126/01/composed\_kernel\_and\_gap.md}\), Sections 2–4. At a flat gauge field every constituent cell path gives the same transport, so \(Q_L(p)=L^{-4}\prod_\mu (1+2\sum_{j=1}^{(L-1)/2}\cos(jp_\mu))\). The literal scalar \(c_L=(1-L^{-1})/2\) on a flat field is constant in the displayed families, and in the determinant lemma one replaces \((s_0,s)\) by \(2(s_0,s)/(L-1)\). Keep the seam outside the final cells, so all substeps see the original AP prescription without any internal seam links. This yields the following exact normalized residues on \(L=9,N=18,m=10^{-6}\), inside #157's stated \(\gamma=1/839808\) real cap:

| Prime | \(D_0(0)\) | \(D_1(0)\) | \(D_0/D_1\) | \(H_0\) | \(H_1\) |
|---:|---:|---:|---:|---:|---:|
| 1801 | 448 | 649 | 700 | 1747 | 927 |
| 3889 | 276 | 2302 | 338 | 3002 | 2524 |

\(H=\partial_t^2\log W(0)\). To replay use \(\texttt{python lattice-rg/verify\_toron\_hessian.py --composed}\). This is a composed-shell, pointwise test, not a Calendar-admitted outer \(d\ge11\) test.

The earlier #140 check \(\texttt{verify\_determinant\_curvature.py}\), lines 265–277 at \(e071c72\), tests the Chebyshev link-price response to powers \(U^n\), and records the coefficient of an inserted operator deformation. It does not evaluate the undeformed thermal finite lattice determinant. #248 uses a positive plaquette-price power as a comparison counterexample, not an exact actual-shell \(W\). #250 already uses the AP/holonomy mechanism; its observable is the low current mass cofactor with nonzero clover. Our observable is the complete partially integrated zero-source shell body determinant and its Hessian on exactly vanishing plaquettes. These are different calculations. None alone determines the actual gauge-and-tag integrated \(\beta\to\infty\) pressure.
