# Spatially separated mass blocks: exact native pressure reduction to history covariance

Keep the actual strict-strip retained-zero history, deterministic real onsite profiles and unchanged flags of [the extensive source theorem](RG_EXTENSIVE_NATIVE_SCALAR_HISTORY.md). In the permitted depth calendar fix a real rectangle \(q_{s,t}=q_0+sv+tw\), \(0\le s\le a,\ 0\le t\le b\), with real fine-site profiles \(v,w\) whose supports \(E,F\) have periodic graph distance \(d>0\). All corners and interior must stay in the donor strip. Write \(A_{s,t}\) for the positive angular auxiliary precision of a single original history, \(R=A_{s,t}^{-1}\), \(B_v=\sum v_xP_x\), and \(H=\theta W_U+hI\), \(h\asymp\beta^{-1}\), for the positive lower form. No claim is made about probability beyond the donor strip or connected gauge mixing. The following removes the *explicit fermion contact* between well-separated blocks at a scale tied to the actual depth \(L\), not merely each point source.

## Two conjugated inverse orientations and weighted Hilbert–Schmidt control

Choose \(\phi(x)=\alpha\min\{\operatorname{dist}(x,F),d\}\). It is zero on \(F\), equals \(\alpha d\) on \(E\), and is Lipschitz \(\alpha\) in graph units. For \(R_\pm=e^{\pm\phi}Re^{\mp\phi}\), let \(\alpha=c/\max(\beta,L)\) with a sufficiently small fixed \(c\) from [the angular comparison](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md). Indeed the Wilson change in precision is \(O(\alpha)\) by the bounded one-hop row/column sums; the collapsed lift has effective range \(O(L)\) and row and column sums \(O(1/L)\), so its change is at most \(C L^{-1}(e^{CL\alpha}-1)=O(\alpha)\). The angular bonus and real scalar profile are diagonal and unchanged. Thus \(\|e^{\pm\phi} A_{s,t}e^{\mp\phi}-A_{s,t}\|\le h/2\), for both signs, via Schur bounds. The real form of each conjugated precision dominates \(H-hI/2\succeq H/2\); in particular \(R_\pm=H^{-1/2}S_\pm H^{-1/2}\), \(\|S_\pm\|\le2\) in ordinary Euclidean norm. This does not require normality or replace the AP seam (unitary signs are bounded only in the Schur step).

For real \(u\) put \(C_{|u|}=H^{-1/2}B_{|u|}H^{-1/2}\). The [native contact Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md) gives
\[
 \|C_{|u|}\|_{\rm HS}^2\le C\,\mathcal L_\beta\|u\|_2^2,\qquad
 \mathcal L_\beta=1+\log(1+\beta)+\beta^2/N^4 .
\]
For instance, the actual trace of the positive mixed norm with \(R_+\) has bound
\[
 \sum_{x,y}|v_xw_y|\|(R_+)_{xy}\|_{\rm HS}^2
 =\operatorname{Tr}(S_+ C_{|w|}S_+^\dagger C_{|v|})
 \le4\,\|C_{|v|}\|_{\rm HS}\|C_{|w|}\|_{\rm HS}.
\]
For \(x\in E,y\in F\), \(R_{xy}=e^{-\alpha d}(R_+)_{xy}\) and \(R_{yx}=e^{-\alpha d}(R_-)_{yx}\). Apply the corresponding bound with \(v,w\) swapped to \(R_-\) and Cauchy in \(x,y\). This gives a bound even before cancellations of the scalar contact:
\[
 \sum_{x,y}|v_xw_y|\,
       |\operatorname{Tr}(R_{xy}R_{yx})|
 \le C\,\mathcal L_\beta e^{-2\alpha d}\|v\|_2\|w\|_2.
\]
In particular the connected original signed scalar Hessian equals its actual angular score covariance up to
\[
 C[\,\mathcal L_\beta e^{-2\alpha d}+e^{-c'\beta^2}\,]\|v\|_2\|w\|_2 .
\]
The exponential signed error is the operator error of the donor, and is kept separate from the spatial decay. There is no artificial factor \(|E||F|\). This suppresses a genuine fermion contact even in arbitrary typical curved fields; it uses angular coercivity rather than the curvature-cap condition.

## Exact finite block transport up to that contact

Set \(p_{st}=p(A_{s,t})>0\) on each angular-positive history. The donor supports the pointwise scalar second derivative \(\partial_s\partial_t\log p_{st}=-\operatorname{ReTr}(R B_vR B_w)/2\) including all links and coincident source terms. Integrating over the rectangle gives
\[
 e^{-\epsilon}\le\frac{p_{ab}p_{00}}{p_{a0}p_{0b}}\le e^\epsilon,\qquad
 \epsilon=C ab\,\mathcal L_\beta e^{-2\alpha d}\|v\|_2\|w\|_2 .
\]
Define \(X=p_{a0}/p_{00}\), \(Y=p_{0b}/p_{00}\) on the original **positive auxiliary** reference law \(\mu_{00}\); their gauge/history dependence is not frozen. Then \(Z_+(q_{ab})/Z_+(q_{00})\) lies between \(e^{\pm\epsilon}\mathbf E_{00}(XY)\), and the two single-block partition ratios are exactly \(\mathbf E_{00}X,\mathbf E_{00}Y\). For the original oriented signed partition functions one obtains
\[
 \left|\log\frac{Z(q_{ab})Z(q_{00})}{Z(q_{a0})Z(q_{0b})}
 -\log\!\left(1+\operatorname{Cov}_{00}(\widehat X,\widehat Y)\right)\right|
 \le \epsilon+C e^{-c'\beta^2},
\quad
 \widehat X=\frac{X}{\mathbf E_{00}X},\quad
 \widehat Y=\frac{Y}{\mathbf E_{00}Y}.
\]
This uses only real endpoint restoration for the four exact signed partitions; no signed configuration-wise division is used. The logarithm on the right is well-defined by positivity of \(XY\), even when its covariance is negative. The same pointwise bound implies that the two-block positive law differs from the **single** positive reference tilted by \(XY\) by a density ratio in \([e^{-2\epsilon},e^{2\epsilon}]\). For a bounded actual history mark, the original signed two-block expectation and this normalized synthetic tilt therefore differ by at most \(\|Y_{\rm mark}\|_\infty(e^{2\epsilon}-1+C e^{-c'\beta^2})\). The auxiliary ratios are not a rule for divided marked Pfaffians. Explicit mass dependence of a mark and any desired relative error at its true propagated scale still require separate controls.

For two extensive \(O(\beta^{-1})\) block mass changes well inside the donor strip, \(d\asymp N\), \(L\le N^{1-\eta}\) with fixed \(\eta>0\), the explicit fermion remainder is smaller than every inverse power of \(N\), since \(\|v\|_2\|w\|_2\) for bounded components is at most \(O(N^4)\). This gives a useful decomposition of the connected low-momentum response: any remaining macroscopic interaction of the two mass perturbations is the connected response of the actual native gauge/history weights. It neither establishes that this covariance is small nor closes the true pole or score. At terminal \(L\asymp N\) the spatial suppression itself need not be small.

[Exact finite inverse-orientation and signed endpoint replay](check_rg_native_separated_mass_contact.mjs).
