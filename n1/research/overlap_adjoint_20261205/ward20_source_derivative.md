# Actual current-source derivatives through every physical zero mode

Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro root.
Date: 5 December 2026, Asia/Shanghai. Research Issue #305.
Input main: cb21183508cb783bdaf09cd3ba66e7a25328bf19.
Candidate gate: E04, subject to distinct full-scope review.

## 1. Original source functional and an exact calculational lift

Use precisely \(D_m,C,\lambda\), the positive Gaussian exponent, the original
Haar measure, all twelve site-spin-color coordinates per site, and the
positive-type gauge factor in the existing packet. The current and curvature
rows are specified in ward20_current_and_defect.md, equations (1) and (20).
No negative-exponent source convention is substituted.

The source-lift notation \(Q,L,G,D',A,M_r\) follows the pinned
[Wilson source-link derivative calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/ward/source_link_derivative.md).
Its actual definitions below differ: this is a same-resolution, normalized
source-calculation identity, not a dimension-reducing RG step. In particular
it does not assert the missing C01 physical fine-block gap.

Use the actual first spatial adjoint shift and its inverse:
\[
 Q=\frac14\left[3\,1+\frac{T_1+T_1^\dagger}{2}\right].
\tag{1}
\]
This averages a field with its two neighboring parallel transports, with
weights \(3/4,1/8,1/8\). Its coefficients sum to one. It is real,
selfadjoint, gauge covariant, spin independent, and commutes with \(C\),
\(\mathrm{chir}\), and \(\mathrm{spinJ}\). The spectral theorem for the
unitary shift gives
\[
 \frac12\,1\le Q\le1,\qquad Q^\dagger Q\ge\frac14\,1.
\tag{2}
\]
There is no field or source dilation: the resolution is unchanged.

Introduce a complete auxiliary Grassmann coordinate \(\chi\) only through
the identity
\[
 \int d\chi\,
 \exp\left\{\frac12(\chi-Q\lambda)^TC(\chi-Q\lambda)\right\}
 =\operatorname{Pf}(C)=1 .
\tag{3}
\]
The original even temporal extent and orientation make the last equality
literal. Thus this auxiliary integral is one, for every original field and
every original gauge configuration. It adds no physical gluino.

Set
\[
 L=D_m+Q^\dagger Q,\qquad G=L^{-1},\qquad
 D'=1-QGQ^\dagger,\qquad A=CD'.
\tag{4}
\]
The original overlap identity \(D+D^\dagger=2D^\dagger D\) gives, for
\(0\le m\le1\),
\[
 \operatorname{Re}L
 =m+(1-m)D^\dagger D+Q^\dagger Q
 \ge(m+1/4)1,
 \qquad \|G\|\le(m+1/4)^{-1}\le4 .
\tag{5}
\]
This is a genuine gap for this specific calculational lift, with no
assumption about the physical inverse \(D_m^{-1}\). Also \(CL\) is skew:
the original \(D_m^TC=CD_m\) is supplemented by the real symmetric,
spin-independent \(Q^\dagger Q\).

Completing the finite Grassmann square gives exactly
\[
\begin{aligned}
 &\frac12\lambda^TCD_m\lambda+
       \frac12(\chi-Q\lambda)^TC(\chi-Q\lambda)\\
 &\qquad=\frac12(\lambda-GQ^\dagger\chi)^TCL
                         (\lambda-GQ^\dagger\chi)
                         +\frac12\chi^TA\chi .
\end{aligned}\tag{6}
\]
The cross term is \(-\chi^TCQ\lambda\). Equality uses
\(G^TC=CG\) and \(Q^TC=CQ^\dagger\); it is valid without inverting \(D_m\)
or \(D'\).

The scalar factor retained after the fine integral is exactly
\(\operatorname{Pf}(CL)\). It is nonzero by (5), real by the original
adjoint real structure, and positive by the gapped homotopy from \(D_m\)
to \(1\) with \(Q\) fixed. At the latter endpoint,
\(\operatorname{Pf}(C(1+Q^\dagger Q))>0\) with the packet's orientation.
No scalar determinant or mass-dependent normalization is divided out.

Physical zero modes remain in the auxiliary description. Indeed
\[
\begin{aligned}
 D'\chi=0,\quad \lambda=GQ^\dagger\chi
 &\ \Longrightarrow\ \chi=Q\lambda,\quad D_m\lambda=0,\\
 D_m\lambda=0,\quad \chi=Q\lambda
 &\ \Longrightarrow\ GQ^\dagger\chi=\lambda,\quad D'\chi=0 .
\end{aligned}\tag{7}
\]
Since \(Q\) is injective, these are inverse maps of the complete kernels.
The gapped lifted Pfaffian therefore does not hide or discard a physical
zero mode; its source-free partner \(M_0(A)\) may vanish.

## 2. Every source coefficient and its actual positive-exponent signs

With the unchanged ordered Berezin convention, define
\[
 M_r(A;f_1,\ldots,f_r)=
 \int d\chi\,e^{\chi^TA\chi/2}(f_1\chi)\cdots(f_r\chi).
\tag{8}
\]
For selected ordered coordinate positions the coefficient is the determinant
of the selected row entries times the complementary Pfaffian, with the
permutation sign for those positions. Summing all positions is the finite
polynomial (8). This construction includes zero vacuum coefficients,
arbitrary kernel dimensions and every source degree.

At a positive-exponent Gaussian the ordered two-field contraction is
\(-A^{-1}\), not \(+A^{-1}\). For example
\[
 \int d\psi_1d\psi_2\,e^{a\psi_1\psi_2}\psi_1\psi_2=1,\quad
 \operatorname{Pf}\begin{pmatrix}0&a\\-a&0\end{pmatrix}=a,\quad
 -\left[\begin{pmatrix}0&a\\-a&0\end{pmatrix}^{-1}\right]_{12}=1/a.
\]
The integral sign here means the established increasing-top-monomial
orientation, independent of a typographical ordering of derivative symbols.
Thus for original rows \(F_1(U),F_2(U)\), the exact original coefficient is
\[
\begin{aligned}
 P_2(U)
 &:=\int d\lambda\,e^{\lambda^TCD_m\lambda/2}
                              (F_1\lambda)(F_2\lambda)\\
 &=\operatorname{Pf}(CL)
       [K_{12}M_0(A)+M_2(A;r_1,r_2)],\\
 K_{12}&=-F_1GC^{-1}F_2^T,\qquad r_s=F_sGQ^\dagger .
\end{aligned}\tag{9}
\]
The \(K_{12}\) here is the displayed ordered two-source contraction; it is
distinct from the central kinetic matrix \(K\) in the current note.

Take \(F_1\) to be any fixed smeared spinor component of the current (1) of
that note. A concrete covariantly averaged curvature spectator is a component
of
\[
 \sum_{x,a}h(x)\gamma(F^a(x))(Q\lambda)^a(x).
\tag{10}
\]
Its row \(F_2\) depends on all four clover loops at \(x\) and on all three
terms in (1). Arbitrary additional gauge-dependent test rows and bounded
smooth gauge spectators are allowed. This makes (9) the actual physical
current-source coefficient, not an unrelated four-mode model.

The same square completion transports every original spectator coefficient
and every retained parity. Equivalently, insert the full terminating source
exponential before (3) and compare each external Grassmann monomial after
(6). The final odd coefficients vanish where required by parity, but no
odd conditional polynomial is deleted.

## 3. Differentiate the scalar, both source rows, the actual average and every minor

Let \(X=X_{e,a}\) be one original-link derivative. All charges and site frames
are fixed. The exact differentiated matrices are
\[
\begin{aligned}
 XL&=XD_m+(XQ^\dagger)Q+Q^\dagger(XQ),\\
 XG&=-G(XL)G,\\
 XD'&=-(XQ)GQ^\dagger-QG(XQ^\dagger)+QG(XL)GQ^\dagger,\\
 XA&=CXD',\\
 X\operatorname{Pf}(CL)&=\frac12\operatorname{Pf}(CL)\operatorname{Tr}(GXL),\\
 XK_{12}&=-(XF_1)GC^{-1}F_2^T
            +F_1G(XL)GC^{-1}F_2^T-F_1GC^{-1}(XF_2)^T,\\
 Xr_s&=(XF_s)GQ^\dagger-F_sG(XL)GQ^\dagger+F_sG(XQ^\dagger).
\end{aligned}\tag{11}
\]
The trace identity is used only for the nonzero lifted Pfaffian. Its
normalization from (3) is exactly one and has derivative zero.

In \(XQ\), the forward adjoint link is replaced by
\(\operatorname{ad}(T_a)\operatorname{Ad}(U_e)\) and the inverse by
\(-\operatorname{Ad}(U_e)^{-1}\operatorname{ad}(T_a)\), retaining the factors
\(1/8\) in (1). The same substitutions in every clover prefix/suffix
give \(XF_1\) and the curvature part of \(XF_2\); the average part of the
spectator additionally supplies its full \(XQ\).
Gauge-dependent smearing rows are differentiated as well.
The actual \(XD_m\) is the full resolvent expression (16) of
ward20_current_and_defect.md, not a nearest-neighbor Wilson replacement.

Differentiating the terminating positive exponential in (8) gives
\[
 XM_r(A;f_1,\ldots,f_r)
 =\sum_{s=1}^r M_r(A;f_1,\ldots,Xf_s,\ldots,f_r)
 +\frac12\sum_{i,j}(XA)_{ij}
                 M_{r+2}(A;e_i,e_j,f_1,\ldots,f_r).
\tag{12}
\]
The inserted positions precede the original rows; \(e_i\) reads the
\(i\)-th complete auxiliary coordinate. Substituting (11)--(12) into the
actual equality (9) gives the full original-link derivative
\[
\begin{aligned}
 XP_2={}&
 \frac12\operatorname{Pf}(CL)\operatorname{Tr}(GXL)
                    [K_{12}M_0(A)+M_2(A;r_1,r_2)]\\
 &+\operatorname{Pf}(CL)\bigg[
   (XK_{12})M_0(A)+\frac12K_{12}\sum_{i,j}(XA)_{ij}M_2(A;e_i,e_j)\\
 &\hspace{24mm}+M_2(A;Xr_1,r_2)+M_2(A;r_1,Xr_2)\\
 &\hspace{24mm}+\frac12\sum_{i,j}(XA)_{ij}
                         M_4(A;e_i,e_j,r_1,r_2)\bigg].
\end{aligned}\tag{13}
\]
This explicitly retains the zero-, two- and four-position minors, the
lifted scalar derivative, both test-row derivatives, every actual averaging
derivative and the complete overlap response. A zero of \(P_2\) is not
a reason to discard its derivative.

For an algebraic sign control take \(A(t)=\operatorname{diag}(tJ,0J)\)
with \(J_{12}=1,J_{21}=-1\), and rows selecting positions three and four.
In the positive-exponent convention,
\[
 M_0(A(t))=0,\quad M_2(A(t);e_3,e_4)=t,\quad
 M_4(A(0);e_1,e_2,e_3,e_4)=1.
\tag{14}
\]
Thus the last line of (13) can survive when the original two-source value
vanishes. This small matrix is only an algebraic control. An actual overlap
example follows next.

## 4. A nonzero original-link derivative of an actual vanishing overlap coefficient

Use the complete thermal \(2^4\) lattice, all links equal to one, and
\(m=1/2\). All \(192\) original modes remain. Let \(A_0=CD_{1/2}(1)\).
This full matrix is invertible and its oriented Pfaffian is positive.
Choose a normalized free plane wave of momentum
\(p=(0,0,0,\pi/2)\). Let \(u\) carry the opposite plane-wave phase,
spin position one and color one; let \(v\) carry this phase, spin position
three and color two. Each site amplitude has modulus \(1/4\), so
the bilinear plane-wave pairing has coefficient one.
Hold the complete original rows
\[
                   F_1=u^TA_0,\qquad F_2=v^TA_0
\tag{15}
\]
fixed during the link variation. Color diagonality gives \(u^TA_0v=0\).
The positive-exponent contraction formula gives
\[
 P_2(1)=\operatorname{Pf}(A_0)\,u^TA_0v=0,\qquad
 XP_2(1)=-\operatorname{Pf}(A_0)\,u^T(XA)v .
\tag{16}
\]
The physical inverse is used here only to check this strictly positive
base point. Formula (13) remains the global zero-mode-safe formula.

Vary all direction-one links by the same \(e^{tT_3}\). Every plaquette
is still one, for every \(t\). On the selected momentum block the donor
Wilson kernel has \(H^2=1\), its first squared-kernel derivative is zero,
and its first ungraded Wilson derivative is
\(\gamma_1\operatorname{ad}(T_3)\). Consequently the exact first
overlap derivative on that block is
\[
 \left.\frac{dD}{dt}\right|_0=\frac12\gamma_1\operatorname{ad}(T_3),
 \qquad
 \left.\frac{dD_{1/2}}{dt}\right|_0
                       =\frac14\gamma_1\operatorname{ad}(T_3).
\tag{17}
\]
For the literal donor spin matrices
\[
 (C\gamma_1)_{13}=i,\qquad
 (\operatorname{ad}T_3)_{12}=-1,
 \qquad
 u^T\left(\frac{dA}{dt}\right)v=-\frac i4 .
\]
Equation (16) therefore gives
\[
 \left.\frac{dP_2}{dt}\right|_0=\frac i4\operatorname{Pf}(A_0)\ne0.
\tag{18}
\]
This global tangent is the sum of the sixteen original direction-one
link derivatives. Translation covariance and the opposite source phases
make their matrix elements equal. For any one such original link,
\[
                    X_{e,3}P_2(1)=\frac i{64}\operatorname{Pf}(A_0)\ne0 .
\tag{19}
\]
The full positive Pfaffian, with no discarded modes, is exactly
\[
 \operatorname{Pf}(A_0)=
 \left(\frac58\right)^6
 \left(\frac58+\frac3{4\sqrt5}\right)^{18}
 \left(\frac58+\frac3{2\sqrt{17}}\right)^{18}
 \left(\frac58+\frac9{4\sqrt{37}}\right)^6>0.
\tag{20}
\]
To count the multiplicities, choose \(n\) spatial momenta equal to \(\pi\).
There are \(2\binom3n\) thermal momenta of that type, the Wilson scalar is
\(2n\), its norm is \(\sqrt{4n^2+1}\), and the massive squared singular
value is \(5/8+3n/(4\sqrt{4n^2+1})\). Each complete momentum contributes
power three to the positive Pfaffian. This gives (20) for \(n=0,1,2,3\).

The rows in (15) are covariant external tensor probes: their color frames,
\(A_0,u,v\), transform together. This is an actual background source
coefficient and its original-link response; it is not a claim of a nonzero
gauge-averaged colored observable. It supplies the required warning against
dropping a zero source value, while the full current-source formula (13)
already covers all gauge-invariant physical contractions.

## 5. Full original-link Haar identity and zero-mass limit

The support of the original gauge density lies inside the open spectral-gap
collar. On that collar \(D_m,Q,G,A\), the scalar lift, all physical source rows
and all of (11)--(13) are smooth. The lifted inverse stays bounded by four
even at \(m=0\). Multiplication by the actual gauge density gives the smooth
zero extension on the full compact product group.

For every smooth bounded gauge spectator \(H_{\rm test}(U)\), Haar invariance
is the following complete, globally defined identity:
\[
\begin{aligned}
0=\int\prod_e dU_e\bigg[
 &\left(\prod_pW_\beta(U_p)\right)
       \big((XH_{\rm test})P_2+H_{\rm test}XP_2\big)\\
 &+H_{\rm test}P_2
   \sum_p\bigg\{e^{(\beta/2)\operatorname{Tr}U_p}
       \left[\frac{\beta}{2}\operatorname{Tr}(XU_p)w(U_p)+Xw(U_p)\right]
                       \prod_{q\ne p}W_\beta(U_q)\bigg\}\bigg].
\end{aligned}\tag{21}
\]
No collar or gauge-action derivative is omitted. For the explicit convolution
\(w(U)=\int f(V)f(U^{-1}V)dV\), \(Xw\) means the derivative under that
actual integral; all derivatives of the compact smooth bump are integrable.
Inserting (11)--(13) into (21) is the source-inclusive physical Haar identity.
Both the original Wilson factor and the smooth positive-type collar remain.
There is no moving frame or unnoticed boundary distribution.

Division of the already integrated equality by the original positive \(Z_m\)
gives its normalized version. Finite complementary minors and the common
gap (5) allow dominated convergence to \(m=0\); \(Z_0>0\) is already proved.
This retains every physical kernel stratum via (7), every possible
zero vacuum coefficient and the full source saturation. It supplies no
massless pointwise physical inverse or continuum-uniform source bound.

The same calculation with \(M_r\) and \(M_{r+2}\) gives every finite source
degree. Thus the exact Ward functional of ward20_current_and_defect.md can
be differentiated or transported through this calculation without losing
test, average, collar, scalar or four-position terms. This is the unchanged
finite-cutoff E04 obligation; dimension-reducing RG and ultraviolet
current subtraction remain separate.
