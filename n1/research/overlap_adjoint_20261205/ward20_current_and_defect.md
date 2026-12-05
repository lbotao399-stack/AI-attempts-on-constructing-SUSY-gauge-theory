# The actual overlap current, separated defect and complete untwisted Ward functional

Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro root.
Date: 5 December 2026, Asia/Shanghai. Research Issue #305.
Input main: cb21183508cb783bdaf09cd3ba66e7a25328bf19.
Candidate gates: E02 and E06, subject to a distinct complete-scope review.

## 1. Fixed conventions and the two differences from the Wilson calculation

The measure is exactly the one in measure_and_chiral.md and gauge_weight.md:
all SU(2) links, all twelve site-spin-color Majorana coordinates per site,
the temporal-antiperiodic seam in direction four, and

\[
 D=\mathrm{overlap}=\frac{1+\mathrm{chir}\,\mathrm{polarity}(H)}2,\qquad
 D_m=m+(1-m)D,\qquad C=\mathrm{spinJ}^{-1}\mathrm{chir},
 \qquad \exp\{\lambda^TCD_m\lambda/2\}.
\]

Use \(0\le m\le1\). All finite identities below also admit their declared
finite-polynomial extensions. No factor of two is absorbed into \(D\) or
the fermion field. The positive fermionic exponent is retained. In particular,
its Berezin equation has a minus contact sign; the Wilson negative-exponent
contact formula cannot be copied.

All matrices \(\gamma_\mu\), \(\mathrm{chir}\), \(C\), and the ordered Berezin
orientation are those in the packet. The color generators and clover current
are the physical source definitions from
[current_and_ward.md at 8dacbdc8b7edef99362347318f66de3fa810fbcd](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
Here their spacetime labels are \(1,2,3,4\), with four temporal, to match the
literal donor basis. This imports definitions and the displayed finite
Clifford/product calculation, not a Wilson-measure theorem.

For \(\beta>0\), set \(g^2=4/\beta\), as in that source, and keep
\[
 T_a=-i\sigma_a/2,\qquad
 \operatorname{tr}(T_aT_b)=-\delta_{ab}/2,\qquad
 S_W=2\sum_p(2-\operatorname{Tr}U_p).
\]
The actual weight is exactly
\[
 \prod_pW_\beta(U_p)
 =e^{\beta\,\#\{p\}}e^{-S_W/g^2}\prod_pw(U_p).
\]
This is an equality, including the constant \(e^{\beta\,\#\{p\}}\), not a
renormalization of the gauge law. Every expectation below is divided by
the original \(Z_m\). Its strict positivity, also at \(m=0\), is an input
from quantitative_normalization.md and spectral_mass.md.

The shifts \(T_\mu\) are the actual full adjoint parallel transports with the
fermionic seam; when acting on curvature they instead have periodic
continuation. They are distinct from the color generators \(T_a\).
Put
\[
 K=\frac12\sum_{\mu=1}^4\gamma_\mu(T_\mu-T_\mu^\dagger).
\]
No change to the actual overlap operator is made by introducing this already
used central Dirac difference.

## 2. Current and the full, weighted gauge force

For each plane use all four positively oriented clover loops based at \(x\):
\[
 F_{\rho\sigma}(x)=\frac18\sum_{p\in\mathrm{clover}_{\rho\sigma}(x)}
                         (U_p-U_p^{-1}),\qquad F_{\sigma\rho}=-F_{\rho\sigma}.
\]
Their successive steps are
\((+\rho,+\sigma,-\rho,-\sigma)\),
\((+\sigma,-\rho,-\sigma,+\rho)\),
\((-\rho,-\sigma,+\rho,+\sigma)\), and
\((-\sigma,+\rho,+\sigma,-\rho)\).
Write \(F_{\rho\sigma}=F_{\rho\sigma}^aT_a\),
\(\gamma^{\rho\sigma}=[\gamma_\rho,\gamma_\sigma]/2\), and
\(\gamma(F^a)=\sum_{\rho,\sigma}\gamma^{\rho\sigma}F_{\rho\sigma}^a/2\).
The full spinor current is
\[
 S_\mu(x)=\sum_a\gamma(F^a(x))\gamma_\mu\lambda^a(x)
 =-\sum_{\rho,\sigma}\gamma^{\rho\sigma}\gamma_\mu
                       \operatorname{tr}(F_{\rho\sigma}(x)\lambda(x)).
\tag{1}
\]
All four output spinor components remain. A physical two-source pairing is
one component of \(\sum_x f(x)S_\mu(x)\), paired with any smooth
gauge-dependent full row \(h(U)\lambda\). Covariant averages and curvature
spectators are instances of such rows, not fixed background vectors.

Let \(X_{e,a}\) differentiate \(U_e\mapsto e^{tT_a}U_e\). On the positive
gauge-weight set the actual site force is
\[
\begin{aligned}
 E_\nu^a(x)=\frac{g^2}{2}\bigg[
 &X_{(x,\nu),a}\log\prod_pW_\beta(U_p)\\
 &+(\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}
     X_{(x-\nu,\nu),b}\log\prod_pW_\beta(U_p)\bigg].
\end{aligned}\tag{2}
\]
It includes, without dropping the collar,
\[
\begin{aligned}
 E_\nu^a(x)={}&-\frac12\left[X_{(x,\nu),a}S_W+
  (\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}X_{(x-\nu,\nu),b}S_W\right]\\
 &+\frac{g^2}{2}\sum_p\left[X_{(x,\nu),a}\log w(U_p)+
  (\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}
                    X_{(x-\nu,\nu),b}\log w(U_p)\right].
\end{aligned}\tag{3}
\]
Every loop derivative replaces a positive occurrence of the original link
by \(T_aU_e\), and a negative occurrence by \(-U_e^{-1}T_a\).
In particular \(X_{e,a}S_W=-2\sum_{p\ni e}\operatorname{Tr}(X_{e,a}U_p)\).

No division by a vanishing collar is used in an integral. The definition
of the force insertion on the entire compact domain is the smooth weighted
expression
\[
\begin{aligned}
 \left(\prod_pW_\beta(U_p)\right)E_\nu^a(x)
 =\frac{g^2}{2}\left[
 X_{(x,\nu),a}\prod_pW_\beta(U_p)
 +(\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}
       X_{(x-\nu,\nu),b}\prod_pW_\beta(U_p)\right].
\end{aligned}\tag{4}
\]
The support lies inside the open kernel-gap collar of gauge_weight.md.
The derivative in (4), all current coefficients and their products extend
smoothly by zero there. Thus the individual force terms below are
integrable even where the logarithmic presentation is unavailable.

## 3. Exact separated divergence at the literal overlap normalization

The central product and Clifford identities, with every term displayed, are
\[
 \frac{A_+B_+-A_-B_-}{2}
 =\frac{A_+-A_-}{2}B+A\frac{B_+-B_-}{2}
  +\frac{(A_+-A)(B_+-B)-(A_--A)(B_--B)}2,
\]
\[
 \gamma^{\rho\sigma}\gamma^\mu
 =\gamma^{\rho\sigma\mu}
       +\delta_{\sigma\mu}\gamma^\rho-\delta_{\rho\mu}\gamma^\sigma .
\]
In the following expressions all color fields have been transported to \(x\):
\[
\begin{aligned}
 R_{\rm product}(x)=\frac12\sum_{\mu,a}\big[&
 \gamma((T_\mu F)^a-F^a)\gamma_\mu((T_\mu\lambda)^a-\lambda^a)\\
 &-\gamma((T_\mu^\dagger F)^a-F^a)\gamma_\mu
                          ((T_\mu^\dagger\lambda)^a-\lambda^a)\big],\\
 R_{\rm Bianchi}(x)={}&\frac12\sum_{\mu,\rho,\sigma,a}
  \gamma^{\rho\sigma\mu}(\nabla_\mu^cF_{\rho\sigma})^a\lambda^a,\\
 R_{\rm force}(x)={}&-\sum_{\nu,a}\gamma^\nu
       \left(\sum_\mu\nabla_\mu^cF_{\mu\nu}-E_\nu\right)^a\lambda^a,\qquad
 R=R_{\rm product}+R_{\rm Bianchi}+R_{\rm force}.
\end{aligned}\tag{5}
\]
Here \(\gamma^{\rho\sigma\mu}\) is the fully antisymmetrized product and
\(\nabla_\mu^c=(T_\mu-T_\mu^\dagger)/2\) on the corresponding field.
The identity is obtained term by term: the first product formula supplies
\(R_{\rm product}\), its curvature derivative and the Clifford formula
supply \(R_{\rm Bianchi}-\gamma^\nu\nabla_\mu^cF_{\mu\nu}\lambda\),
and its fermion derivative supplies \(\gamma(F)K\lambda\).
Adding and subtracting (2) and then using the exact equality
\[
 K=2D_m-2m+\big[K-2(1-m)D\big]
\]
gives
\[
\begin{aligned}
 \sum_\mu\partial_\mu^cS_\mu={}&-\gamma^\nu E_\nu^a\lambda^a
       +2\gamma(F^a)(D_m\lambda)^a-2m\gamma(F^a)\lambda^a\\
       &+\gamma(F^a)\big([K-2(1-m)D]\lambda\big)^a+R.
\end{aligned}\tag{6}
\]
Color and spacetime repeated indices have their full ranges. The coefficient
of the actual force is exactly \(-1\), or \(+2\) in the color-trace form.
The factor two in front of \(D_m\) is essential: the full overlap has not
been replaced by twice itself. The term \(K-2(1-m)D\), the product,
Bianchi and collar contributions are all retained.

For the packet's positive Gaussian exponent, the left Berezin derivative
gives
\[
\begin{aligned}
 0&=\int d\lambda\,
  \partial_{\lambda_j}\!\left(e^{\lambda^TCD_m\lambda/2}O\right),\\
 \left\langle(D_m\lambda)_iO\right\rangle
   &=-\sum_j(C^{-1})_{ij}\left\langle\partial_{\lambda_j}O\right\rangle .
\end{aligned}\tag{7}
\]
For \(O=(h_1\lambda)\cdots(h_r\lambda)\),
\[
 \partial_{\lambda_j}O=
 \sum_{s=1}^r(-1)^{s-1}(h_s)_j
              (h_1\lambda)\cdots\widehat{(h_s\lambda)}\cdots(h_r\lambda).
\tag{8}
\]
Rows are held fixed for this fermionic derivative; their original-link
derivatives are separately included below and in ward20_source_derivative.md.

Let \(f\) have the antiperiodic continuation dual to the current, and let
\(h(U)\lambda\) have no row support at sites where \(f\ne0\). Exact summation
by parts and (6)--(8) give the separated identity
\[
\begin{aligned}
 -\sum_{x,\mu}(\partial_\mu^cf)(x)\langle S_\mu(x)(h\lambda)\rangle
 =\sum_x f(x)\left\langle\left[
 -\gamma^\nu E_\nu^a\lambda^a-2m\gamma(F^a)\lambda^a
 +\gamma(F^a)([K-2(1-m)D]\lambda)^a+R
 \right](x)(h\lambda)\right\rangle .
\end{aligned}\tag{9}
\]
For overlapping supports, add exactly
\[
 -2\sum_{x,i,j}f(x)\,(C^{-1})_{ij}
       \left\langle[\gamma(F(U))]_{x,i}\partial_{\lambda_j}O\right\rangle ,
\tag{10}
\]
where the \(i\) sum is the current's full site-spin-color row at \(x\).
There is no pointwise physical inverse in (7)--(10).

Every unnormalized source coefficient is a complementary Pfaffian minor.
On the compact collar the coefficients and their link derivatives are
continuous in \(m\). Compact dominated convergence and \(Z_0>0\) therefore
give the exact normalized zero-mass endpoint, including (4). This is a
fixed-cutoff statement, not a claim of a continuum estimate.

At \(m=0\), an ordered \(r\)-source coefficient can be nonzero on a kernel
stratum only if its rows saturate the whole kernel and the kernel dimension
is at most \(r\). The adjoint real structure pairs each chiral zero space:
each chiral zero multiplicity is even. Consequently a two-source coefficient
can occur at an invertible background or at a two-dimensional kernel, the
latter necessarily of index \(+2\) or \(-2\). Their occurrence on the admitted
domain is not assumed or excluded. It vanishes on every kernel of dimension
at least four, including the known smooth index-eight sectors. Higher
spectators retain their higher saturation sectors. No global index-\(4\mathbb Z\)
theorem is inferred.

## 4. Full untwisted variation, including the normalization-dependent coefficient

Let \(\xi(x)\) be any commuting four-component spinor, periodic in space and
antiperiodic in time. Put the single infinitesimal odd parameter on the left.
Use the actual odd derivation
\[
\begin{aligned}
 Q_\xi U_{x\mu}&=v_{x\mu}^aT_aU_{x\mu},\\
 v_{x\mu}^a&=\frac g2\left[
 \lambda_x^{aT}C\gamma_\mu\xi_x+
 (\operatorname{Ad}U_{x\mu})^{ab}
                   \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
 Q_\xi\lambda_x^a&=+\frac2g\,\gamma(F_x^a)\xi_x .
\end{aligned}\tag{11}
\]
Both spinors in each link tangent change sign at the thermal seam, so the
link variation is periodic; the fermionic variation has the original
antiperiodicity. No spinor component, supercharge parameter or gauge
coordinate is projected out. The color covariance is the original one.

The relative sign and factor in the last line are fixed by the positive
fermion exponent and the literal half-normalized overlap, respectively.
They are not new field or source normalizations. Indeed the exact free
symbol is
\[
 D(p)=\frac12\left[1+
 \frac{-1+\sum_\mu(1-\cos p_\mu)+i\sum_\mu\gamma_\mu\sin p_\mu}
 {\sqrt{1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)}}\right],
 \qquad \partial_{p_\mu}D(0)=\frac{i\gamma_\mu}{2}.
\tag{12}
\]
Thus (11) is the four-component untwisted gauge/curvature spinor variation
for this unrescaled kinetic convention. The next calculation verifies the
relative coefficients on the actual interacting regulator, instead of
inferring a Ward identity from a continuum algebra.

The product Haar/Berezin divergence of (11) vanishes. The fermion shift is
independent of \(\lambda\). The first endpoint of \(v\) is link independent;
for the other endpoint,
\[
 \sum_aX_{(x,\mu),a}v_{x\mu}^a=0,
 \qquad
 \sum_a(\operatorname{ad}T_a)_{ab}=0.
\tag{13}
\]
This is the antisymmetry of the SU(2) structure constants at the repeated
index. It proves the Haar statement with the actual averaging factors.
The site-spin-color frame and \(C\) are fixed, so the bundle-identification
term is zero for an explicit reason. All gauge-dependent transports in
observables are varied; they are not frozen by this frame choice.

## 5. Complete action variation and the one defect functional

On the positive-weight set the action, up to the retained constant gauge
factor, is
\[
 S_{\rm total}=\frac{S_W}{g^2}-\sum_p\log w(U_p)
                         -\frac12\lambda^TCD_m\lambda .
\]
Its use is shorthand for differentiating the globally smooth weighted
polynomial. Logs at the zero collar never enter an integral.
The odd Leibniz rule gives
\[
\begin{aligned}
 Q_\xi\frac12\lambda^TCD_m\lambda
 &=(Q_\xi\lambda)^TCD_m\lambda
                       -\frac12\lambda^TC(Q_\xi D_m)\lambda\\
 &=(Q_\xi\lambda)^TCD_m\lambda
       +\frac12\sum_{e,a}v_{e,a}\lambda^TC(X_{e,a}D_m)\lambda .
\end{aligned}\tag{14}
\]
The second equality moves the odd \(v\) past the first \(\lambda\).
Together with \(\gamma(F)^TC=-C\gamma(F)\), (2) and (11), it yields
\[
\begin{aligned}
 Q_\xi S_{\rm total}={}&\frac1g\sum_x\xi_x^TC
        \left[-\gamma^\nu E_\nu^a\lambda^a
                            +2\gamma(F^a)(D_m\lambda)^a\right](x)\\
 &-\frac g4\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(
 X_{(x,\mu),a}D_m+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
                   X_{(x-\mu,\mu),b}D_m\right)\lambda\right].
\end{aligned}\tag{15}
\]
The full nonlocal overlap link derivative, not a Wilson hopping derivative,
occurs in the cubic term. It is explicitly
\[
\begin{aligned}
 X D_m&=(1-m)X D,\\
 XD&=\frac{\mathrm{chir}}{\pi}\int_0^\infty\left[
 (XH)(H^2+t^2)^{-1}
 -H(H^2+t^2)^{-1}\big(H(XH)+(XH)H\big)(H^2+t^2)^{-1}
 \right]dt .
\end{aligned}\tag{16}
\]
The full donor \(H\) is differentiated by replacing every forward adjoint
link with \(\operatorname{ad}(T_a)\operatorname{Ad}(U_e)\), and every
inverse with \(-\operatorname{Ad}(U_e)^{-1}\operatorname{ad}(T_a)\), with
unchanged spin factors and seam signs. Formula (16) differentiates
\(\mathrm{polarity}(H)=(2/\pi)\int_0^\infty H(H^2+t^2)^{-1}dt\).
The uniform collar gap \(H^2>(2/5)1\), its finite operator bound and the
integrable resolvent decay justify the derivative on a neighborhood of the
whole support. All original modes, including physical zero modes of \(D\),
remain.

Define the single defect through its full expression
\[
\begin{aligned}
 B(x)={}&-R(x)+2m\gamma(F^a)\lambda^a(x)
                  +\gamma(F^a)([2(1-m)D-K]\lambda)^a(x)\\
 &-\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(
 X_{(x,\mu),a}D_m+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
                  X_{(x-\mu,\mu),b}D_m\right)\lambda\right].
\end{aligned}\tag{17}
\]
Equations (6) and (15) imply exactly
\[
 Q_\xi S_{\rm total}
       =\frac1g\sum_x\xi_x^TC\left[\sum_\mu\partial_\mu^cS_\mu+B\right](x).
\tag{18}
\]
This retains the collar force in \(R_{\rm force}\), the explicit mass,
the overlap kinetic mismatch, the point-split cubic response and every
product/Bianchi term. A continuum coincident Fierz identity cannot delete
the cubic term in (17).

## 6. Arbitrary ordered sources, contact order and the actual boundary

Let \(O(U,\lambda)\) be any finite ordered polynomial with smooth gauge
coefficients. The global integral of the odd change of its weighted
polynomial vanishes by (13). Equivalently, with the action insertion ordered
before \(O\),
\[
 \langle Q_\xi O\rangle=\langle(Q_\xi S_{\rm total})O\rangle .
\]
The complete regulated Ward identity is therefore
\[
 -\sum_{x,\mu}(\partial_\mu^c\xi_x)^TC\langle S_\mu(x)O\rangle
 =g\langle Q_\xi O\rangle-\sum_x\xi_x^TC\langle B(x)O\rangle .
\tag{19}
\]
For an ordered row word the actual source variation is
\[
\begin{aligned}
 Q_\xi\!\left[h(U)(F_1\lambda)\cdots(F_r\lambda)\right]
 ={}&(Q_\xi h)(F_1\lambda)\cdots(F_r\lambda)\\
 &+h\sum_{s=1}^r(-1)^{s-1}(F_1\lambda)\cdots
       \left[(Q_\xi F_s)\lambda+F_s(Q_\xi\lambda)\right]\cdots(F_r\lambda),\\
 Q_\xi F_s&=\sum_{e,a}v_{e,a}X_{e,a}F_s .
\end{aligned}\tag{20}
\]
The order displayed in the bracket is part of the statement. All curvature
loops, covariant averages and gauge-dependent test rows are differentiated
by the same original-link product rule as in (16).
If an external odd source \(\eta_s\) is placed on the left and held fixed,
\(Q_\xi[\eta_sF_s\lambda]=-\eta_sQ_\xi[F_s\lambda]\).
Thus every degree/parity and every coincident source contact is present.

There is no discarded boundary term: the gauge integral is over the full
compact group and its smooth supported density is differentiated before
zero extension. Formula (4) is the collar term. There is no moving-bundle
term: the full original site frame is fixed. The spin structure is retained
in every shift and in the test parameter. A spinor constant on a fundamental
time interval develops a seam in its antiperiodic central difference; that
seam remains on the left of (19).

For completeness the identity has a regular version at \(\beta=0\).
Divide (19) by \(g^2\) before taking that endpoint. Then \(Q_\xi/g\) has
link coefficient \(1/2\) and fermion coefficient \(2/g^2=\beta/2\);
the left coefficient is \(\beta/4\), while \(B/g^2\) is read from (17)
with the weighted collar term (4). Every coefficient is polynomial in
\(\beta\), or a derivative of the original smooth \(W_\beta\), with no
inverse \(\beta\) remaining. Compact dominated convergence gives the
endpoint identity. The canonical-coupling presentation (11)--(19) is stated
for \(\beta>0\).

The proof is an exact regulator-level statement with its nonzero defect.
It neither asserts \(B=0\), supplies renormalized current subtraction,
establishes reflection positivity, nor constructs continuum supercharges.
It is useful precisely because it identifies all terms that the November
full-source blocking/comparison must subsequently transport and control.
