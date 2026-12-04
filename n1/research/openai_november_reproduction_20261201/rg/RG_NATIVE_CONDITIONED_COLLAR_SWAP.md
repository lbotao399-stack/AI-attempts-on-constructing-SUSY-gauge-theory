# Native collar swap: local Pfaffian dependence and the exterior obstruction

Work with the same strict-strip positive primitive gauge/tag/noise donor and original AP/charged precision as in RG_NATIVE_RELATIVE_MASS_COLLAR. This is a conditioned-fiber estimate, not a claim that the exterior has been integrated or that the signed critical history is built.

## Four physical corners, no unproved interpolation

Fix the complementary primitive exterior z. Two disjoint primitive collars with sufficiently padded dependency halos determine local additive changes \(\Delta_U=P_U\Delta_U P_U\) and \(\Delta_V=P_V\Delta_VP_V\) to the precision, in disjoint site regions U,V. Here "padded" means every changed term, including induced diagonal, flag and collapsed-lift entries, has all row/column support in the corresponding halo, and no term depends on both collars. Retain the actual seam when crossing it. The local pure Wilson actions (and any local primitive seed likelihoods) have zero mixed logarithmic increment because a factor does not see both collars; this must be checked in whatever coordinate description is used. In these hypotheses the four precisions are \(A,A+\Delta_U,A+\Delta_V,A+\Delta_U+\Delta_V\). Write \(R_{xy}\) for the inverse at corner (x,y).

An exact supported determinant identity (assuming the three needed inverses exist) is
\[
 \frac{\det A_{11}\det A_{00}}{\det A_{10}\det A_{01}}
 =\det_V\!\bigl(I-P_VR_{10}P_U\Delta_U\,P_UR_{01}P_V\Delta_V\bigr).
\]
Indeed use the determinant lemma on U⊕V relative to \(A_{00}\), then divide out its diagonal blocks \(I+R_{00,UU}\Delta_U\) and \(I+R_{00,VV}\Delta_V\). The Schur complement and cyclic \(\det(I-PQ)=\det(I-QP)\) absorb each inverse using \(R_{10,VU}=R_{00,VU}(I+\Delta_U R_{00,UU})^{-1}\), and analogously for \(R_{01,UV}\). Equivalently use \(A_{10}A_{00}^{-1}A_{01}=A_{11}+\Delta_U R_{00}\Delta_V\) and cyclically reduce. No interpolation between gauge configurations is invoked.

Suppose the four corners are in the donor's positive admissible set and obey its clipped Combes–Thomas lower bound \(H/2\), \(H\succeq hI\), \(h\asymp\beta^{-1}\), and local heat diagonal \(\operatorname{Tr}P_xH^{-1}P_x\le C\). Set \(d=\operatorname{dist}(U,V)\), \(\alpha=c/\max(\beta,L)\), and \(D=\|\Delta_U\|\|\Delta_V\|\). For the product S inside the determinant its two cross legs give
\[
 \|S\|\le 4h^{-2}D e^{-2\alpha d},
 \qquad
 \|S\|_1\le C h^{-1} D\sqrt{|U||V|}\,e^{-2\alpha d}.
\]
For the latter, write each conjugated inverse as \(H^{-1/2}TH^{-1/2}\), \(\|T\|\le2\). Use either fixed projected leg for the Hilbert–Schmidt heat bound, with \(\|H^{-1/2}\|\le h^{-1/2}\) on the other leg, and then apply Schatten Hölder. If heat input is unavailable, the operator bound times \(\min\{\dim U,\dim V\}\) is enough. For \(\|S\|<1\), \(|\log|\det(I-S)||\le\|S\|_1/(1-\|S\|)\) by the log series. The oriented positive Pf donor density contributes half this log determinant (use absolute determinant of the admitted full donor ratio, not a new Pf orientation). Therefore the conditional bracket obeys
\[
 \left|\log\frac{w(x,y|z)w(x',y'|z)}{w(x,y'|z)w(x',y|z)}\right|\le
 \kappa=\frac{\|S\|_1}{2(1-\|S\|)}.
\]
Uniform estimates on all admissible four-corner swaps follow at \(d\gg\max(\beta,L)\log N\) for polynomial supports and bounded changes.

## What is conditioned away, and what is not

If the full conditional support is a Cartesian domain and all corners obey the bound, integrate in \(x',y'\) to get \(e^{-\kappa}\le d\mu_{XY|z}/d(\mu_{X|z}\mu_{Y|z})\le e^\kappa\). This controls all positive localized tilts, even extensive ones. The actual support need not be Cartesian: a global admissibility indicator must not be assumed stable under swaps. There is a weighted fallback that exposes precisely the cost of that issue. Let \(f=f(x)>0,g=g(y)>0\). On the product of base primitive coordinates define
\[
 A=f(x)g(y)w(x,y)w(x',y'),\qquad B=f(x)g(y)w(x,y')w(x',y).
\]
The desired conditional ratio is \(\int A/\int B\). If good four-corner rectangles have \(A/B\in[e^{-\kappa},e^\kappa]\), and \(b_A,b_B\) are the bad-rectangle probabilities under separately normalized A,B, then
\[
 e^{-\kappa}(1-b_B)\le\frac{\int A}{\int B}\le\frac{e^\kappa}{1-b_A}.
\]
This follows directly by restricting both integrals to the good set, and it includes unweighted-support zeros among bad rectangles. Absolute bad probability under a neutral field, without comparison in the two tilted swap laws, does not suffice.

Finally let \(\bar f(z)=\mathbf E(f|z),\bar g(z)=\mathbf E(g|z)\) on the actual native exterior law. If a uniform conditional relative factor \(e^{\pm\epsilon}\) has been proved, then the *ambient* log covariance ratio differs by at most \(\epsilon\) from
\[
 \log \frac{\mathbf E_z[\bar f(z)\bar g(z)]}
                {\mathbf E_z[\bar f(z)]\,\mathbf E_z[\bar g(z)]}.
\]
This follows by the tower property with positive means. It cannot be dropped: let a common exterior bit z have probability 1/2, set x=y=z independently *conditional on z* (or add independent small noise at each collar), and choose \(f(x)=1+R x\), \(g(y)=1+R y\). Conditional ratio is exactly one, while ambient ratio tends to two as \(R\to\infty\) without local noise. A common rarer exterior mode gives an arbitrarily large ratio. Thus the current advance only removes direct separated Pf dependence on admissible conditioned fibers. The next native measurement/gauge estimate is exterior-mediated normalized conditional-mean covariance (and tilted swap-tail control if flags are not rectangular), not increased order of a local Pf truncation. No mass tuning, Ward sign, or score increment follows.

## Exact replay

The companion script completed 1,658 exact BigInt checks, covering nonsymmetric finite precisions, rank-one and rank-two collar changes, signed determinant-ratio order, both tilted swap normalizers, and the rare exterior mediator. These are algebraic checks, not native ensemble sampling.
