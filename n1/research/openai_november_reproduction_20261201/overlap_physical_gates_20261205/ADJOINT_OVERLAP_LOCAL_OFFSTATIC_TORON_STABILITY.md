# Localized genuinely off-static stability of the canonical terminal toron lower

Scope: exact physical adjoint overlap, half normalization, AP, fine cutoff N, fixed terminal cell count with b=N/M_t and rank r. Start from a static nonflat reference from ADJOINT_OVERLAP_STATIC_MAGNETIC_TORON_CANONICAL_HAAR_LOWER.md on its true compact common holonomy group (e.g. fixed U(1) centralizer). In temporal gauge place the variable holonomy on the wrapping sheet. Now allow genuinely time-dependent and noncommuting changes in arbitrary subsets of spatial/temporal fine links away from this sheet and from each time-wrap plaquette, with a uniform small global weighted budget below. All unmodified wrap plaquettes stay exactly as in the reference, so both the actual pure Wilson action and any local plaquette collar product have the same angular dependence (constant in this construction). Alternatively a uniform fixed oscillation of their combined log weight across angles costs only its exponential; do not assert uniform Haar when that condition is absent. In the constructed family the conditional angular parameter is integrated with its actual Haar measure; this is not a claim that one common holonomy sheet is a conditional parametrization of generic ambient compact fields.

## Trackable local spectral norm

Take \(\epsilon=1/N\), \(\widetilde D_0\) formed by replacing the singular values of the exact reference \(D_0\) by \((s^{2m}+\epsilon^{2m})^{1/(2m)}\), with the same singular basis (an arbitrary unitary extension on the zero space). Assume uniformly in holonomy and each fine coordinate \(x,a\) the local inverse-column estimate
\[
 \|\widetilde D_0^{-\dagger}\delta_{x,a}\|\le C_{\rm loc}.
\]
On the good angular interval G, where reference \(\sigma_{\min}(D_0)\ge c/N\), the same estimate for \(D_0^{-\dagger}\) follows by scalar comparison. This is not a uniform lower singular bound and holds for the bounded continuum-scale static Abelian nonflat class proved earlier. In that class \(\|D_0-D_{\rm free}\|\le C/N\) on the same AP and holonomy grid (operator-norm Wilson sign perturbation in the uniform kernel gap). The elementary norm inequality \(\|D_{\rm free}v\|\le\|D_0v\|+C\epsilon\|v\|\) gives
\[
 D_0^\dagger D_0+\epsilon^2 I
 \succeq c_C(D_{\rm free}^\dagger D_{\rm free}+\epsilon^2 I).
\]
Comparing inverses and using \(\widetilde s^2\ge(s^2+\epsilon^2)/2\) reduces the local diagonal inverse bound to the free shifted four-dimensional Riemann sum of \(C/(|q|_{\rm torus}^2+\epsilon^2)\). This is uniformly finite even for arbitrary temporal twist: each small shell contains \(O((1+N|q|)^4)\) modes; divide by N⁴ and sum dyadically, with the possibly exact zero at most O(N^-2). Here D_0 is normal and its capped singular matrix can be chosen normal, so no untracked left/right diagonal change is used.

Define \(\mathcal B=\sum_e\|U_e-U^{(0)}_e\|_{\rm adj}\) on the changed links, including any genuinely time-dependent links (and uniform in the holonomy parameter if variants depend on it). The true Wilson kernel difference \(\Delta H\) is a sum of coordinate rank-one terms supported only at the original changed-link endpoints, with sum of absolute coefficients \(\le C\mathcal B\) by finite spin/color coordination. If the max change is sufficiently small, both true Hermitian Wilson kernels stay in a common fixed gapped spectral set; this follows also from sufficiently small \(\mathcal B\). The sign functional calculus uses fixed contours around the positive and negative intervals. The resolvent identity gives for each contour point
\[
 (H-z)^{-1}-(H_0-z)^{-1}=-(H-z)^{-1}\Delta H(H_0-z)^{-1}.
\]
The perturbed resolvent has bounded operator norm. The reference resolvent has a uniform absolute exponential kernel bound via finite-range conjugation: conjugate by \(\exp(\theta\,d(\cdot,x))\), with torus distance first and small fixed \(\theta\); the finite-range norm deviation is O(\theta), smaller than the fixed contour gap. The resulting exponential row has uniform \(\ell^1\) norm even across AP sign cuts. Its product with the referenced inverse therefore satisfies
\[
 \|\langle y|(H_0-z)^{-1}\widetilde D_0^{-1}\|\le
 \sum_x |(H_0-z)^{-1}_{yx}|
 \|\widetilde D_0^{-\dagger}\delta_x\|\le C.
\]
Expand \(\Delta H\) as the bounded coordinate rank-one sum, integrate the contour with these two bounds and the unitary charge/gamma factors. This proves the cutoff-uniform **relative trace norm**
\[
 \|(D-D_0)\widetilde D_0^{-1}\|_1\le C\mathcal B
 \quad\hbox{at every angle},\qquad
 \|(D-D_0)D_0^{-1}\|_1\le C\mathcal B
 \quad\hbox{on G}.
\]
One can instead track the sharper link/source-weighted influence by summing the actual per-endpoint norms \(\|\widetilde D_0^{-\dagger}(H_0-\bar z)^{-1}\delta_y\|\) times its local update coefficient along the contours. No Schatten estimate treats all modes as if at the smallest singular value. This improvement matters: the crude global inverse norm would charge \(N\mathcal B\).

## Original canonical top, source, and spectral gate

Let \(\widetilde F_0=|\det \widetilde D_0|^{1/2}\), from the static proof; its angular ratios are bounded above/below uniformly. The actual off-static positive top coefficient is still \(T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP_b])\) with **its own** root projection \(P_b=Q_b^\dagger Q_b\), \(t=(bc_b)^{-1}\). In
\[
 (D+tP_b)\widetilde D_0^{-1}
 =D_0\widetilde D_0^{-1}+
 (D-D_0)\widetilde D_0^{-1}+tP_b\widetilde D_0^{-1}
\]
the reference is a contraction; the last term has trace norm at most \(rt/\epsilon=O_{M_t}(1)\) for any actual P_b. A contraction plus E has singular values at most \(1+s_i(E)\), hence determinant modulus at most \(\exp(\|E\|_1)\). The actual top on all angles, even at full zeros, is bounded above by \(C_{M_t}\exp(C\mathcal B)\widetilde F_0\). No stability approximation to the long rooted-tree operator is needed; its original coisometry and fixed rank are exactly sufficient here.

On G, if the uniform local budget is small enough that \(C\mathcal B\le1/2\), the second relative trace-norm estimate gives \(|\det(D D_0^{-1})|\ge \exp(-2C\mathcal B)\) by the absolutely convergent trace log at I. It also gives \(\|D^{-1}\|\le2\|D_0^{-1}\|=O(N)\). The original real Pf sign on this interval is fixed by continuity through the small link interpolation; outside G use the admitted real nonnegative physical Pf orientation, or interpret the result as an absolute comparison only. Since the static proof gives \(F_0\ge c\widetilde F_0\) on G, both actual canonical comparison and actual terminal good event survive:
\[
 \frac{\int_G |\operatorname{Pf}(CD)|\,dH}{\int T_b\,dH}\ge c_{M_t,\eta,C_{\rm loc}}>0 ,
\]
and \(\sigma_{\min}(D_b)\) is bounded below there by the **actual** covariance \(D_b^{-1}=a_b I+b^{-1}Q_b(D^{-1}-I)Q_b^\dagger\). The exact Gaussian-ordered original source is left intact, with its finite-rank noise contact. All of its fixed-resolution minors remain bounded by the physical top weight as before; no retained cofactor in a static comparison is substituted for the genuinely off-static one.

This permits finitely many noncommuting time-dependent magnetic defects of fixed small actual link amplitude independent of cutoff, arbitrary locations away from the seam, or many links with summably small amplitude, and retains the true induced changes of the source geometry. It does not include a positive density of ordinary thermal perturbations, whose sum of actual angles need not remain small. No claim that this neighborhood is typical in the full law, no ambient bound, no score.

## Actual low count stability at and above the physical \(1/N\) window

The same relative estimate also preserves the fine singular-value count without spatial Fourier for the perturbed field. Let \(E=(D-D_0)\widetilde D_0^{-1}\), \(\|E\|\le1/4\). On the reference spectral subspace with singular values \(s_0\ge u\ge\epsilon\), one has \(\|\widetilde D_0 v\|\le 2^{1/(2m)}\|D_0v\|\) by common singular axes. Consequently
\[
 \|Dv\|\ge\|D_0v\|-\|E\|\,\|\widetilde D_0v\|\ge \tfrac12u\|v\|.
\]
Singular-value minimax gives \(n_D(s)\le n_{D_0}(\max(\epsilon,2s))\) (interpret strict boundaries by limits). Thus the original static four-dimensional fine low count \(C(1+Ns)^4\) at physical sampled holonomies carries to the genuinely off-static field, up to constants and with \(O(1)\) modes allowed below \(\epsilon\). No fine eigenmode correspondence or shared Fourier basis for D is assumed. This does not by itself estimate their retained spectral *weights* or give an ambient average; the above good-interval bound uses the exact raw preconditioner instead.
