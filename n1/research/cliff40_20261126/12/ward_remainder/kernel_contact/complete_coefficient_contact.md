# Full odd Majorana kernel contact in the W5 coefficient value norm

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent. Task Cliff40-12,
[Issue 146](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/146);
Wilson–Majorana route, unchanged C15 criterion. Parent PR167:
9ce8a0d8426c15488b61b60059a7ffa06b4021a0.

**New bounded result.** For the original fixed-forest Majorana block,
the full odd kernel contact has operator bounds
\[
\begin{array}{c|c}
h&\text{coefficient value norm multiplier}\\ \hline
1&(8+168g^2)\displaystyle\sum_x\|\xi_x\|_1\\
2&(10+336g^2)\displaystyle\sum_x\|\xi_x\|_1 .
\end{array}                                                     \tag{1}
\]
Here \(\|\xi_x\|_1\) is the sum of absolute values of the four
coordinates of the complete commuting test spinor in the original
Clifford basis. All four coordinates remain arbitrary. This explicitly
displayed test budget is not declared independent of the support of
an extensive test. Every source radius remains unchanged.

The input is the entire relative density, including its body. The
norm is the order-zero part of W5 equation (4): the sum of weighted
absolute values of **individual coefficient suprema**, with the sum
outside the compact gauge supremum. For a commuting or countable
source family the complete weighted sum must be finite.
The inherited symbols \(h,\rho,F,Q,\lambda,\chi,C,\xi\) retain the
meanings in the sources below. The two uses of \(F\) are the source's
full polynomial \(F(\lambda,\eta)\) and, inside \(\gamma(F)\), its
clover curvature. No fermion or source coefficient is omitted.

## 1. Exact map and imported result

Use the kernel and conditional **reference** Gaussian in
[the pinned PR164 proof, equations (1)–(3)](upstream/kernel_derivative_bound.md):
\[
\begin{aligned}
K&=3^{-6V_c}\exp\!\left[-\frac32
  \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^TC
  \left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right],\\
d\gamma_0&=2^{-6V_f}d_C\lambda\,e^{-\lambda^TC\lambda},\\
\mathbb E_QF&=
\frac{\int d\gamma_0\,KF}{2^{-6V_c}e^{-\chi^TC\chi}}
=\mathbb E_\zeta F(Q^T\chi/\sqrt3+\zeta,\eta),\\
\mathbb E(\zeta\zeta^T)&=
\left(\frac12\mathbf1-\frac16Q^TQ\right)C^{-1}.
\end{aligned}                                                     \tag{2}
\]
There are 81 fine sites in each cell. The fixed increasing-coordinate
forest has one orthogonal adjoint transport of weight \(1/9\) from each
site. Thus \(QQ^T=\mathbf1\); \(Q\) is spin independent. This is the
original fixed forest, **not** the average over all shortest paths
at an arbitrary curved field. No identity for the latter average is
inferred. The original antiperiodic temporal extension is retained.

The denominator in (2) is the fixed normalized contact reference, whose
Grassmann exponential has a terminating inverse. It is not the physical
Pfaffian. All physical interactions and sources are in \(F\).

PR164 proves, directly in this coefficient value norm and at \(h=1,2\),
\[
\|\partial_{e,a}^{\,K}\mathbb E_QF\|_{h,\rho}
\le16\|F\|_{h,\rho}.                                               \tag{3}
\]
The superscript means that only the kernel is differentiated; every
coefficient of the input is held at the real base gauge field.
This imported result is equation (4), with the separate coefficient
proof (8b)–(8c), at commit
c3085e621cdbabf77a9966a3fa21bb3af83e53e6. Its C10 odd-contact bound
is not a premise for (1).

## 2. Complete contraction and mean budget

For one original canonical fine coordinate, the full mean in (2)
has at most three color coefficients at its unchanged spinor position.
Each coefficient has compact supremum at most \(1/(9\sqrt3)\).
The covariance has operator norm at most \(1/2\). Every selected
even-coordinate contraction is its **full** covariance Pfaffian,
bounded by \(2^{-k/2}\) for \(k\) selected coordinates. Apply this
Pfaffian bound before summing over the subsets of contracted
coordinates. Thus one fine monomial of degree \(n\), with all its
source tags held in their original order, has output price at most
\[
\left(\frac{h}{3\sqrt3}+\frac1{\sqrt2}\right)^n.                    \tag{4}
\]
This is a coefficientwise estimate before the gauge supremum. There
is no pairing factorial. The two effective coordinate prices satisfy
\[
\frac1{3\sqrt3}+\frac1{\sqrt2}<\frac{17}{18}<1,\qquad
\frac2{3\sqrt3}+\frac1{\sqrt2}<\frac{41}{36}<2.                     \tag{5}
\]
Indeed \(1/(3\sqrt3)<7/36\) and \(1/\sqrt2<3/4\), each verified
by squaring positive rational inequalities.

The full Gaussian integration-by-parts identity is
\[
\mathbb E_Q\!\left[
  \left(\chi-\frac{Q\lambda}{\sqrt3}\right)F\right]
=\frac23\chi\,\mathbb E_QF
-\frac1{3\sqrt3}QC^{-1}\mathbb E_Q[\partial_\lambda F].              \tag{6}
\]
Here \(\partial_\lambda\) is the vector of left Grassmann
derivatives with respect to every original fine coordinate.
To prove (6), translate \(\lambda=Q^T\chi/\sqrt3+\zeta\) and use
\[
\mathbb E(\zeta F)=
\left(\frac12\mathbf1-\frac16Q^TQ\right)C^{-1}
\mathbb E(\partial_\lambda F),\qquad
Q\left(\frac12\mathbf1-\frac16Q^TQ\right)C^{-1}
=\frac13QC^{-1}.                                                  \tag{7}
\]
The first identity follows by differentiating the full Grassmann
generating exponential, hence holds for every coefficient and every
parity of \(F\). The left derivative and source order fix its sign.

In the original charge basis \(C^{-1}\) has one unit-modulus entry
in each row and column. Consequently every entry of \(QC^{-1}\)
has supremum at most \(1/9\). For a degree-\(n\) monomial the sum
of its derivative prices and its geometric bound are
\[
n\left(\frac{h}{3\sqrt3}+\frac1{\sqrt2}\right)^{n-1}
\le\frac{h^n-\left(\frac{h}{3\sqrt3}+\frac1{\sqrt2}\right)^n}
 {h-\frac{h}{3\sqrt3}-\frac1{\sqrt2}}
\le\frac{h^n}{h-\frac{h}{3\sqrt3}-\frac1{\sqrt2}}.                                             \tag{8}
\]
The first inequality is the complete finite geometric sum with
each of its \(n\) terms at least the effective coordinate price
to the power \(n-1\). Thus (6) is
controlled without an input-degree or lattice-volume factor.

## 3. Full fine-fermion variation of the kernel

The original rescaled odd variation, with the retained \(\chi\)
held fixed, is
\[
\begin{aligned}
gQ_\xi\lambda&=-\gamma(F)\xi,\\
gv_{x\mu,a}&=\frac{g^2}{2}
 \left[\lambda_x^{aT}C\gamma_\mu\xi_x+
       (\operatorname{Ad}U_{x\mu})^{ab}
       \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
gQ_\xi K&=-\sqrt3
 [Q\gamma(F)\xi-g(Q_\xi Q)\lambda]^TC
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)K .
\end{aligned}                                                     \tag{9}
\]
The final expression contains the complete cubic contact from the
gauge variation of the average. Equations (9) are inherited from
the pinned original Ward theorem and PR164, not redefined here.

For each of the six clover planes the full adjoint curvature vector
has Euclidean norm at most \(2\) on every compact background.
Transporting that vector preserves this bound, so each transported
color coefficient separately has supremum at most \(2\).
The six original Clifford plane words are unit monomial matrices:
each preserves the complete spinor \(\ell^1\) norm. Summing all
three output colors, with the actual \(1/9\) averaging weight, gives
\[
\sum_{\text{all coarse color and spinor coordinates}}
 \sup_U|(Q\gamma(F)\xi)_{\text{coordinate}}|
\le\frac{3\cdot6\cdot2}{9}\sum_x\|\xi_x\|_1
=4\sum_x\|\xi_x\|_1.                                             \tag{10}
\]
This bounds the sum of individual coefficient suprema; it does not
exchange the coefficient sum with the gauge supremum.

Insert (6) into the first term of (9). Multiplication by the
uncontracted coarse row costs \(h\), and (8) bounds the full
contracted row. The result is
\[
\left\|
\frac{\int d\gamma_0\,(gQ_\xi K)_{\lambda}F}
     {2^{-6V_c}e^{-\chi^TC\chi}}\right\|_{h,\rho}
\le4\left[\frac{2h}{\sqrt3}
           +\frac1{27\left(h-\frac{h}{3\sqrt3}-\frac1{\sqrt2}\right)}\right]
  \sum_x\|\xi_x\|_1\|F\|_{h,\rho}.                                \tag{11}
\]
The subscript denotes the first, fine-fermion-shift contribution
of (9); it does not alter the complete kernel.
The rational bounds are
\[
\begin{aligned}
h=1:&\quad
4\left[\frac{2}{\sqrt3}+\frac1{27\left(1-\frac1{3\sqrt3}-\frac1{\sqrt2}\right)}\right]
<4\left[\frac76+\frac23\right]=\frac{22}{3}<8,\\
h=2:&\quad
4\left[\frac{4}{\sqrt3}+\frac1{27\left(2-\frac2{3\sqrt3}-\frac1{\sqrt2}\right)}\right]
<4\left[\frac73+\frac4{93}\right]=\frac{884}{93}<10.
\end{aligned}                                                     \tag{12}
\]

## 4. Varying the complete average

The norm of the actual odd scalar multiplier for one original
forest edge and one adjoint generator is
\[
\|gv_{x\mu,a}\|_{h,\rho}
\le\frac{hg^2}{2}
\left(\|\xi_x\|_1+3\|\xi_{x+\mu}\|_1\right).                         \tag{13}
\]
The factor \(3\) is the sum of individual compact suprema of the
three adjoint coefficients; no Hilbert-row bound is substituted
for it. Every endpoint retains its four spinor coordinates.

Apply (3) to the entire input \(gv_{e,a}F\), keeping this input
at the real base field in that kernel-only derivative. Then sum
over the actual forest edges and all three adjoint generators.
The increasing-coordinate forest has 80 edges, indegree at most
one and outdegree at most four. Hence the weight assigned to any
site in (13) is at most \(4+3=7\). It follows that
\[
\left\|
\frac{\int d\gamma_0\,(gQ_\xi K)_{Q}F}
     {2^{-6V_c}e^{-\chi^TC\chi}}\right\|_{h,\rho}
\le16\cdot\frac h2\cdot3\cdot7\,g^2
 \sum_x\|\xi_x\|_1\|F\|_{h,\rho}
=168hg^2\sum_x\|\xi_x\|_1\|F\|_{h,\rho}.                           \tag{14}
\]
Each coarse forest has disjoint fine-site support. Thus this
estimate has no hidden count of cells or edges.
Combining (12) and (14) proves (1), including the cubic contact.

## 5. Physical use and unproved obligations

The complete relative-density Ward insertion still includes
\[
gQ_\xi F+
\left[gQ_\xi\log\pi_j(U)
      +2(\gamma(F)\xi)^TC\lambda\right]F,                           \tag{15}
\]
where \(\pi_j\) is the inherited positive joint gauge reference
when present. The physical normalized forward gauge kernel also
has its own variation and normalization derivative. The Gaussian
reference term in (15) is not a derivation on relative densities;
its opposite interaction contact must be combined before asking
whether the total physical defect is small.

Equation (1) bounds only the explicitly identified kernel contact.
Its constant term does not vanish with \(g\). It does not prove
smallness of the complete supersymmetry defect, a sign for the
physical Pfaffian, or physical conditional gauge mixing.
All clover links, including those outside the averaging cell, are
retained in functional support. Connected activities must retain
their actual support union. W5's ordered gauge jets, growing
direction weights, and support norms require separate estimates.
At later steps, pulling variations back to microscopic links
requires the actual chain rule and path multiplicities.

This supplies a complementary complete-norm kernel term to
the neighboring full-remainder response theorem. It is not
a comparison between the C10 and W5 norms and not a completed
next-input closure theorem. No milestone status or score changes.

## 6. Reproducibility and attribution

The source registry pins main and the exact imported PR164 proof;
the latter is copied byte for byte under upstream for offline replay.
The verifier checks all source bytes, all four-spinor Clifford
words, the actual 81-site forest, a complete 972-to-12 coordinate
coisometry with nonconstant compact transports, the full covariance
and contraction identity, and all rational constants. It also
rejects missing-mean and missing-contraction alternatives to (6).

The finite certificate does not establish the analytic theorem by
itself. Sections 2–4 contain the all-degree norm proof. The separate
scope review is an internal AI review from the same model family,
not external human refereeing or formal verification.
