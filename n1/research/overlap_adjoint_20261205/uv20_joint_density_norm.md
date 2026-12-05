# Complete overlap density norm for the actual physical block: C10

Author: ChatGPT GPT-6 Astra Pro `/root/overlap_uv20`. Human operator:
Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai. Task #305;
route `adjoint_overlap`; input main
`cb21183508cb783bdaf09cd3ba66e7a25328bf19`.

Use exactly the full-field physical block in
[uv20_exact_blocking.md](uv20_exact_blocking.md), including its plus exponent,
Haar fibers, contact covariance, temporal seam, and physical scale factors.
The norm below is the existing exterior decomposition norm from the pinned
[Wilson density note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/joint_density_norm.md).
Its analytic input is proved again for this actual overlap measure. No
physical measure is replaced by the auxiliary contact reference used to
estimate its complete relative density.

## 1. A norm on every degree, before any integration

For a complete spinor row and finitely many source tags use the existing
row size

\[
h\|f\|_2+\sum_j\rho_j|c_j|
\quad\hbox{for}\quad f^T\lambda+\sum_jc_j\eta_j,
\qquad h>0,\quad\rho_j>0.
\]

For a homogeneous exterior polynomial take the infimum of the sums of the
absolute coefficients times the products of these row sizes, over its
finite wedge decompositions. Sum over **all** degrees, including degree 0,
and take the supremum over the entire compact gauge-link domain. The source
weights `rho_j` are the previously chosen weights of actual source tags;
they do not alter any source in the physical integral.

This is an honest finite-dimensional norm. Its triangle inequality follows
by joining decompositions, homogeneity by rescaling coefficients, and each
coordinate coefficient is bounded by the corresponding row-size product
using the determinant Hadamard inequality. Thus a nonzero coefficient has
strictly positive norm. A zero scalar coefficient causes no difficulty.
Concatenating wedge decompositions proves the exact product estimate

\[
\|FG\|_{h,\rho}\le\|F\|_{h,\rho}\|G\|_{h,\rho}.
\]

Let a normalized auxiliary Grassmann Gaussian have skew covariance of
operator norm at most `M`, and let its mean be `T chi`. For any selected
`2r` full spinor rows, orthonormalize their span. In that frame the covariance
compression has norm at most `M`; its determinant has absolute value at
most `M^{2r}`. Pfaffian congruence and `Pf^2=det` give

\[
\left|\left\langle\prod_{a=1}^{2r}f_a^T\zeta\right\rangle\right|
\le M^r\sqrt{\det(FF^\dagger)}
\le M^r\prod_{a=1}^{2r}\|f_a\|_2.
\]

Rank-deficient rows give zero on both sides of the determinant bound.
There is no Wick factorial. Expanding each linear form into mean, centered
noise and tag, and summing which rows are contracted, is bounded by the
product of the row-size sums. Taking the infimum over decompositions gives

\[
\left\|\left\langle F(T\chi+\zeta,\eta)\right\rangle\right\|_{h',\rho}
\le\|F\|_{\|T\|h'+\sqrt M,\rho}.
\]

This bound includes every generated degree and all local source insertions;
odd contractions vanish, while uncontracted odd rows and source tags remain.

## 2. The plus-sign contact reference and exact conditional block

At each complete fine lattice use the normalized reference

\[
d\gamma_0(\lambda)=2^{-6V}d\lambda\,
 e^{+\lambda^TC\lambda},
\qquad
\langle\lambda\lambda^T\rangle_{\gamma_0}=-\frac12C^{-1}.
\]

The original Berezin measure is unchanged because this expression is only
the explicitly factored reference in a density identity. Its integral is
`2^{-6V} Pf(2C)=1`, using the original `Pf(C)=1`.
Under the actual block, the coarse covariance is

\[
-\frac13C^{-1}
-\frac13Q\left(\frac12C^{-1}\right)Q^T
=-\left(\frac13+\frac16\right)C^{-1}
=-\frac12C^{-1}.
\]

Thus the reference is stationary under the actual physical block. The
complete conditional fine reference has mean and covariance

\[
\frac{Q^\dagger\chi}{\sqrt3},\qquad
-\left(\frac12 1-\frac16Q^\dagger Q\right)C^{-1}.
\]

These follow either by completing the full skew Gaussian or by its joint
Schur covariance: the fine/coarse cross covariance is
`-C^{-1}Q^T/(2 sqrt(3))`, the coarse covariance is `-C^{-1}/2`, and the
coarse covariance inverse cancels their common charge factor. Since
`Q^dagger Q` is an orthogonal projection, the positive scalar factor in
the conditional covariance has eigenvalues `1/3` and `1/2`. Its norm is at
most `1/2`, and its invertibility concerns only this fixed auxiliary
reference, not a physical Dirac matrix.

At the existing radius `h=h'=2`,

\[
\frac2{\sqrt3}+\frac1{\sqrt2}
<\frac65+\frac34=\frac{39}{20}<2.
\]

The first two strict inequalities are respectively equivalent, after
squaring positive quantities, to `100<108` and `8<9`. Therefore the
complete conditional fermion block has norm at most one at radius 2.
Conditional probability Haar integration also has norm at most one, by
the triangle inequality and the gauge supremum. Their combination is the
actual physical block applied to the complete relative density; it keeps
the original action, determinant and sources in that density.

For `b=3^j`, the conditional fine mean is `b^{-1/2}Q_b^dagger chi_b` and
the conditional covariance is

\[
-\left(\frac12 1-\frac1{2b}Q_b^\dagger Q_b\right)C^{-1}.
\]

The same bound follows directly or by composing the one-step contractions.
The formula includes every fine coordinate; no zero mode is projected out.

## 3. Actual overlap density membership and the full extensive price

For `0<=m<=1`, the original source-bearing density relative to Haar and
`d gamma_0` is exactly

\[
2^{6V}\prod_pW_\beta(U_p)
\exp\!\left[
 \frac12\lambda^TC(D_m-2)\lambda+\eta^TF\lambda\right].
\]

Multiplication by the reference exponential cancels the displayed `-2`
and recovers `exp(+lambda^T C D_m lambda/2)` and the original source rows.
There is no hopping normalization or determinant-root factor in this route.
The density is assigned its already proved weighted zero extension wherever
the bare overlap formula is outside its admitted neighborhood.

The literal unitary `chir polarity(H)` gives

\[
\begin{aligned}
D_m-2&=\frac{m-3}{2}1+
       \frac{1-m}{2}\mathrm{chir}\,\mathrm{polarity}(H),\\
\|D_m-2\|&\le\frac{3-m}{2}+\frac{1-m}{2}=2-m,\\
\|C(D_m-2)\|_1&\le12V(2-m).
\end{aligned}
\]

For a complex skew matrix its unitary two-form decomposition gives pairs
with coefficients equal to one singular value from each repeated pair.
The sum of their absolute values is half the trace norm. The product
inequality and exponential series therefore give

\[
\|e^{\lambda^TA\lambda/2}\|_h
\le\exp\left(\frac{h^2}2\|A\|_1\right).
\]

The packet's original [gauge weight](gauge_weight.md#1-exact-gauge-weight-and-admitted-domain)
has `0<=240^2(2-Tr U)<1` on the nonzero bump support, hence
`1/[1-240^2(2-Tr U)]>=1` and `0<=f(U)<=e^{-1}`. Its Haar measure has
total mass one, so

\[
0\le w(U)=\int f(V)f(U^{-1}V)\,dV\le e^{-2},\qquad
0\le W_\beta(U)\le e^{\beta-2},
\]

because `Tr U<=2` and `beta>=0`. There are exactly `6V` unoriented
plaquettes. Therefore
`0<=prod_p W_beta(U_p)<=exp[(6 beta-12)V]`. At radius 2 the exact resulting
bound on the complete relative density is

\[
\begin{aligned}
\|\rho\|_{2,\rho_j}
&\le\exp\!\left[
 \{6\log2+6\beta-12+24(2-m)\}V
 +2\sum_j\rho_j\sup_U\|F_j(U)\|_2\right]\\
&\le\exp\!\left[
 (36+6\beta+6\log2)V
 +2\sum_j\rho_j\sup_U\|F_j(U)\|_2\right].
\end{aligned}
\]

All constants and the extensive volume cost are explicit. The supremum
allows the original gauge-dependent source rows. For general `m>=0`, the
same proof uses the exact operator bound
`||D_m-2||<=(|m-3|+|m-1|)/2`; the finite density remains in the norm domain.
No vacuum coefficient is divided out in either version.

## 4. Physical source rescaling and the actual full coarse image

An extensive envelope `exp(-kV)||F||` changes after one physical block to
an envelope with coefficient `81k`, because `V=81V_c`. After `j` steps
that coefficient is `81^j k`. This loss is retained explicitly; a
contractive unnormalized relative-density map is not a uniform normalized
physical correlation estimate.

For a retained degree-`r` mean term, each of its full spinor rows has
operator loss `b^{-1/2}`, hence the product loss is `b^{-r/2}`. Tags of
original spectators retain their assigned weights. A smooth physical
spinor test has counting row `a^{5/2}` times its sampled values; its row
norm is exactly `sqrt(a)` times the cellwise physical `L^2` norm when that
norm is defined with the same cellwise counting quadrature `a^4 sum`:

\[
\left(\sum_x|a^{5/2}f(x)|^2\right)^{1/2}
=a^{1/2}\left(a^4\sum_x|f(x)|^2\right)^{1/2}.
\]

All noise contractions and retained-scale contact terms use the exact
covariance formula in the blocking note. Thus product, contraction,
conditional integration and physical rescaling bounds apply to the
specified actual map on every finite polynomial, through singular physical
propagators and zero scalar coefficients. The gauge supremum and Haar
fibers range over all coarse links; the image is not clipped to a coarse
admissible subset.

This supplies C10's norm-and-operator obligation. It does not assert small
polymer activity of the actual critical density, a rooted determinant
expansion, a fine fluctuation gap, a source-independent uniform normalization
through arbitrarily many cutoffs, or the missing C11–C18 induction bounds.
