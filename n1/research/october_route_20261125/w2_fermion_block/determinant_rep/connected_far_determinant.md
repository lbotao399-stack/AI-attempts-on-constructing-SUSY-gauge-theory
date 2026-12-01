# Connected far-determinant localization in October's support price

Task: W2, Issue #116, covariance-to-body interface supporting W3 (#117).
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`determinant_rep` agent. Internal AI research; independent review is required.
Date: 25 November 2026.

## Scope, notation, and exact input

This note supplies the far regular-activity estimate left open as O2.1 in
[PR #124 note 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/16_determinant_in_rep.md).
It concerns the **bare, single ratio-3 Gaussian body factor**, with the
centered all-shortest-path average of note 15. It does not assert that the
actual output at every later level is the same Wilson operator.

The normalization is the canonical one: the fermion block produces
`3^(-6 V_c) Pf(C M)/Pf(C)` and retains the coarse Majorana/source polynomial,
with `M = D_W(m) + Q^T Q`. No determinant or vacuum scalar is discarded.
The factor `-6 V_c log(3)` remains a vacuum contribution. The matrix `M`
in this note is the actual fluctuation matrix, not note 16's numerical
inverse-gap constant, which had also been denoted `M`.

`F = log(Pf(C M)/Pf(C))` is the real branch fixed by positive accretivity
and the Pfaffian orientation of note 15. `T = 1 - M/10800` is a proof device.
`B, q, r, kappa` are October's native-ball radius, direction power,
derivative order, and support exponent. A support is priced by
`exp(kappa coverNumber(B,X))`, where the union of the covering native
max-distance balls must be connected. This is the literal definition in
[`YM/Lattice/Support.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean)
and [`BudgetPoint.mass`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean).
The new temporary indices below label an exact decomposition of this same
functional; they do not change the regulator or its normalization.

The W2 bare estimates used here are, for every compact link configuration
and `|m| <= 1/108`,

\[
 \operatorname{Re}M\ge\frac1{108}I,
 \qquad \|M\|<10,
 \qquad M^\dagger=\gamma_5M\gamma_5.
 \tag{1}
\]

They follow from note 15's covariant Poincare inequality with `B_3=27` and
`gamma_(3,1)=1/54`, as reviewed separately in the W2 packet. The gap is
one-step and has no dependence on volume or the compact links. The
centered block is spin-trivial, has norm at most one, and uses paths of
at most four links inside each 81-site cell. No coisometry is needed here.

## 1. A complex contraction for the actual operator

Replace each adjoint link matrix and its inverse by complex multiplicative
perturbations whose relative errors have operator norm at most `eta`.
The Wilson hopping terms give `8 eta`; each `Q` path has length at most
four, so the two factors in `Q^sharp Q` give

\[
 \|M(z)-M\|
 \le8\eta+(1+\eta)^8-1
 \le(8+2^8-1)\eta=263\eta,
 \qquad 0\le\eta\le1.
 \tag{2}
\]

Here `sharp` replaces inverses algebraically; it is a holomorphic
continuation of transpose, not complex conjugation of the variables.
For `eta <= 1/113616`, (2) is at most `1/432`.
For every vector, (1) gives

\[
 \begin{aligned}
 \|T\psi\|^2
 &=\|\psi\|^2-\frac2{10800}\operatorname{Re}\langle\psi,M\psi\rangle
       +\frac1{10800^2}\|M\psi\|^2\\
 &\le\left(1-\frac2{10800\cdot108}
             +\frac{100}{10800^2}\right)\|\psi\|^2
 =\left(1-\frac1{1166400}\right)\|\psi\|^2.
 \end{aligned}
\]

Since `sqrt(1-x) <= 1-x/2` for `0 <= x <= 1`,

\[
 \|T(z)\|
 \le1-\frac1{2332800}+\frac1{10800\cdot432}
 =1-\frac1{4665600}=:\rho<1.
 \tag{3}
\]

For ordered left derivatives, use the same multiplicative-chart convention
as note 16. If

\[
 \sup_e\sum_j|z_j|\,\|\operatorname{ad}A_{j,e}\|
 \le s_0:=\frac1{227232},
 \tag{4}
\]

then the errors of both the link multiplier and its inverse are at most
`exp(s_0)-1 <= 2s_0 = 1/113616`. Thus (3) holds on these complex polydiscs.
This proves a holomorphic germ bound, not just a compact real-axis bound.

The source's real branch is consequently

\[
 F(U)=6V\log10800-\frac12\sum_{k\ge1}\frac1k\operatorname{Tr}T(U)^k.
 \tag{5}
\]

Each finite-volume series converges normally on (4). The scalar factor in
(5) and all terms of its sum remain present.

## 2. Group powers before expanding spatial blocks

Assume `B >= 6` and every fine period is at least `100(B+1)` and divisible
by three. Set

\[
 s=\left\lfloor\frac{2B+1}{12}\right\rfloor\ge1,
 \qquad 6s\le B.
 \tag{6}
\]

Partition each periodic **cell** coordinate into intervals of integer
length between `s` and `2s`. This is possible: take `floor(N/s)` intervals
for a cell period `N`, and distribute the remainder as evenly as possible.
Their Cartesian products form disjoint boxes. Let `P_a` be the orthogonal
projection onto the full twelve spin-color coordinates of all fine sites
in box `a`. Its rank is at most

\[
 d_B:=12(6s)^4.
 \tag{7}
\]

In cell coordinates, `T` has propagation at most one: the Wilson operator
couples neighboring cells and `Q^TQ` couples sites in one cell. The link
dependence of every entry lies in the same visited cells. Let `Z_a` be the
fine sites in the `s`-cell max-distance collar of box `a`, and choose the
integer center `o_a` of its fine-site box. Then

\[
 Z_a\subset\{x:\operatorname{sep}(x,o_a)\le6s\}
       \subset\{x:\operatorname{sep}(x,o_a)\le B\}.
 \tag{8}
\]

Every entry of `P_a T^ell P_b`, `1 <= ell <= s`, is a holomorphic function
of links with both endpoints in `Z_a`. Such an entry can be nonzero for at
most `3^4 = 81` choices of `b`: a path of at most `s` cell steps cannot
cross an entire neighboring interval of length at least `s` and then
enter the following interval. Neighboring box centers have max-distance
at most `6s`; their native `B`-balls therefore intersect.

Retain the exact denominators in (5): every `k > s` has the unique form

\[
 k=ns+\ell,\qquad n\ge1,\quad1\le\ell\le s.
 \tag{9}
\]

For a closed box word `a_0,a_1,...,a_n,a_0`, put

\[
 \begin{aligned}
 Z_{n,\ell,\boldsymbol a}
 &=\operatorname{Tr}\big(
  P_{a_0}T^\ell P_{a_1}T^sP_{a_2}\cdots T^sP_{a_n}T^sP_{a_0}\big),\\
 Z^{\leftarrow}_{n,\ell,\boldsymbol a}
 &=\operatorname{Tr}\big(
  P_{a_0}T^sP_{a_n}T^s\cdots P_{a_2}T^sP_{a_1}T^\ell P_{a_0}\big),\\
 \Psi_{n,\ell,\boldsymbol a}
 &=-\frac{Z_{n,\ell,\boldsymbol a}
          +Z^{\leftarrow}_{n,\ell,\boldsymbol a}}{4(ns+\ell)}.
 \end{aligned}
 \tag{10}
\]

The reversed word equals the complex conjugate on compact real fields:
use `T^dagger = gamma_5 T gamma_5`, commute `gamma_5` through the spatial
projectors, and cancel the intervening `gamma_5^2`. The paired expression
(10), rather than an antiholomorphic real-part operation, defines its
complex germ. Each `Psi` is real on the real domain, separately gauge
invariant, and local on

\[
 X_{n,\ell,\boldsymbol a}=\bigcup_{i=0}^nZ_{a_i},
 \qquad o_{n,\ell,\boldsymbol a}=o_{a_0}.
 \tag{11}
\]

Indeed, a sitewise gauge transformation conjugates each matrix factor;
the adjacent gauge matrices cancel through `P_a`, and the trace closes.
Both word orientations use only the collars in (11). These are the full
collars of all possible fine paths, not just the box endpoints.

The native balls in (8) have a connected union along the word, so

\[
 \operatorname{coverNumber}(B,X_{n,\ell,\boldsymbol a})\le n+1,
 \qquad
 \max_{x\in X_{n,\ell,\boldsymbol a}}\operatorname{sep}(x,o_{a_0})
 \le6s(n+1).
 \tag{12}
\]

Completeness of the spatial projections gives the exact identity

\[
 F=6V\log10800
   -\frac12\sum_{k=1}^s\frac{\operatorname{Tr}T^k}{k}
   +\sum_{n\ge1}\sum_{\ell=1}^s\sum_{\boldsymbol a}
       \Psi_{n,\ell,\boldsymbol a}.
 \tag{13}
\]

In particular, this is not the incorrect replacement of `log(1-T)` by
`s^(-1) log(1-T^s)`. All residues and their `1/(ns+ell)` factors are kept.

## 3. Rooted absolute convergence with the connected support cost

On the complex domain (4), (3) and (7) imply

\[
 |\Psi_{n,\ell,\boldsymbol a}|
 \le\frac{d_B}{2(ns+\ell)}\rho^{ns+\ell}
 =:b_{n,\ell}.
 \tag{14}
\]

For a fixed root box there are at most `81^n` words. The last closing
edge adds no independent choice. Define only for this estimate

\[
 a_B=81e^\kappa\rho^s.
 \tag{15}
\]

If `a_B < 1`, (12)--(14) give

\[
 \begin{aligned}
 &\sum_{n\ge1}\sum_{\ell=1}^s\sum_{\boldsymbol a:a_0=a}
  e^{\kappa\operatorname{coverNumber}(B,X_{n,\ell,\boldsymbol a})}
  |\Psi_{n,\ell,\boldsymbol a}|\\
 &\le\frac{d_Be^\kappa}{2}
       \sum_{n\ge1}a_B^n\sum_{\ell=1}^s\frac{\rho^\ell}{ns+\ell}\\
 &\le\frac{d_Be^\kappa}{2}\sum_{n\ge1}\frac{a_B^n}{n}
 =-\frac{d_Be^\kappa}{2}\log(1-a_B).
 \end{aligned}
 \tag{16}
\]

There is no factor depending on the total lattice volume in this rooted
bound. Every trace label has genuinely local gauge dependence. The
convergence gain comes from the norm of a full `T^s` block, before
expanding block words. It does not assume absolute convergence of the
fine hopping/path expansion, which note 16 correctly found unavailable.

## 4. Exact affine-Hessian extraction without a filled large box

October requires each nonwrapping regular activity to have zero flat
Hessian on affine directions. It does not require that its complete
Hessian vanish on all directions. The following extraction uses that
literal requirement and leaves the quadratic term explicit.

For each label in (10), if `(X,o)` is nonwrapping, use the existing six
oriented plaquette types `pi=(mu,nu)`, `mu<nu`, and an orthonormal basis
of October's `SU(2)` color space. For each type and color, take the affine
direction with its `nu`-link component equal to `lift(x-o)_mu` times that
color, and all other components zero. Its lattice curl is the constant
unit color in type `pi`. Call this direction `A_(pi,a)` in this paragraph.

At the flat field the first derivative is invariant under simultaneous
constant gauge conjugation. The adjoint of `SU(2)` has no invariant linear
functional, so this first derivative is zero. Gauge invariance then gives

\[
 H_\Psi[d\omega,A]=0,
 \qquad
 H_\Psi[A_{\pi,a},A_{\pi',b}]
       =h_{\pi\pi'}\delta_{ab}.
 \tag{17}
\]

The first identity follows by differentiating the exact gauge-change
identity twice. For the second, constant gauge changes leave the Hessian
invariant; the only invariant bilinear form in the adjoint of `SU(2)` is
the given color inner product. This does not require space-time isotropy.

For completeness, an arbitrary affine direction
`A_mu(x)=a_mu+sum_nu d_(mu,nu) lift(x-o)_nu` differs from the above
constant-curl representative by a zero-curl affine field. Its linear
coefficient matrix is symmetric. If that symmetric matrix is `S`, the
site polynomial

\[
 \omega(x)=-\sum_\mu x_\mu\big(a_\mu-\tfrac12S_{\mu\mu}\big)
           -\tfrac12\sum_{\mu,\nu}S_{\mu\nu}x_\mu x_\nu
\]

has `omega(x)-omega(x+mu)=a_mu+sum_nu S_(mu,nu)x_nu` on the support.
Nonwrapping permits this local polynomial to be extended to torus sites.
This is the literal local agreement used by `LinearJet.gradient_agrees`
and `LinearJet.hessian_curl` in the inherited
[`VERIFIED_RESET_STEP/Affine.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Affine.lean).
The displayed sign of the potential corresponds to the outgoing
`omega(x)-omega(x+mu)` gauge convention; the source's `gradient` uses the
opposite sign, which does not change the Hessian nullspace. Thus (17)
reduces every affine Hessian to its constant curls without asserting that
a nonperiodic affine field is a global torus gradient.

Let `F_pi(U,o)` be the existing October curvature of the type-`pi`
plaquette based at `o`, with its existing color inner product. Set

\[
 \mathcal Q_\Psi(U)
   =\frac12\sum_{\pi,\pi'}h_{\pi\pi'}
       \langle\mathcal F_\pi(U,o),\mathcal F_{\pi'}(U,o)\rangle,
 \qquad
 E_\Psi=\Psi-\Psi(\mathbf1)-\mathcal Q_\Psi.
 \tag{18}
\]

The six root plaquettes lie in `Z_(a_0)`, so (18) does not enlarge (11).
Both terms are real and gauge invariant. The first derivative of
curvature is the lattice curl with its existing normalization: see
`Gauge.leading_curvature` in
[`YM/Gauge/Curvature.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Curvature.lean)
and the source's plaquette product rule. Consequently

\[
 E_\Psi(\mathbf1)=0,\qquad
 H_{E_\Psi}[A,A']=0\quad\hbox{for every pair of affine directions}.
 \tag{19}
\]

For wrapping labels set `Q_Psi=0`, `E_Psi=Psi-Psi(1)`. October imposes
no affine-Hessian clause on those labels. This retains winding and
finite-volume terms; it does not remove them.

Equations (13) and (18) keep every `Psi(1)` in the vacuum scalar and every
`Q_Psi` in an explicit curvature-square family. The latter still needs
the actual symmetry/coupling/loop matching before full `Rep` membership.

## 5. October derivative prices and an explicit entry condition

Write `d=max_(x in X) sep(x,o)`. In the inherited defining `SU(2)`
representation the physical color inner product is `-tr(XY)/2`.
For real color `A`, its two defining eigenvalues are `+i|A|,-i|A|`;
the adjoint eigenvalues are `0,+2i|A|,-2i|A|`. Hence
`||colorMat(A)||_op=|A|` and `||ad A||_op=2|A|`. These are conversion
identities for the existing normalization, not a new choice of norm.
On (4), Cauchy's formula with radii
`s_0/(2k alpha_i)`, where `alpha_i=max_(e in X)|A_(i,e)|`, gives

\[
 |\operatorname{leftDerivs}\Psi[A_1,\ldots,A_k]U|
 \le b_{n,\ell}\left(\frac{2k}{s_0}\right)^k\prod_i\alpha_i.
 \tag{20}
\]

For the affine tests in (17), the two-direction bound gives

\[
 |h_{\pi\pi'}|\le\frac{16b_{n,\ell}}{s_0^2}(1+d)^2.
 \tag{21}
\]

A root plaquette has four links. Its curvature and each derivative of
order `k` are bounded by `2*4^k product(alpha_i)`, including `k=0`.
Leibniz on the two curvatures gives `4*8^k product(alpha_i)`. There are
36 ordered plaquette-type pairs. Thus the factor in the `Q_Psi` bound is
`(1/2)*36*16*4=1152`. Root-plaquette direction bounds are at most
`t*3^q`. Since `t<=1`, `q>=2`, `r>=6`, and `s_0<=1`, all orders `0<=k<=r`
are bounded by

\[
 |\operatorname{leftDerivs}E_\Psi[A_1,\ldots,A_k]U|
 \le b_{n,\ell}
 \left[2\left(\frac{2r}{s_0}\right)^r
       +\frac{1152}{s_0^2}(8\,3^q)^r\right](1+d)^p,
 \qquad p=(q+1)r+2.
 \tag{22}
\]

This is stronger in its real-domain scope than `supBounds`: it holds on
all compact configurations, hence on the healthy set. In (22), `p` is
the same harmless upper exponent used in note 16; it dominates both
`qr` and `2`.

Denote the explicit square bracket in (22) by `C_(q,r,s_0)` only inside
the following bound. Using (12), `1+6s(n+1)<=(6s+1)(n+1)`, and

\[
 (n+1)^p/n\le2^pn^{p-1},\qquad
 \sum_{n\ge1}n^{p-1}a^n
 \le(p-1)!\frac{a}{(1-a)^p},\quad0\le a<1,
\]

one obtains the actual rooted support/derivative price

\[
 \sup_o\sum_{i:o_i=o}e^{\kappa\operatorname{coverNumber}(B,X_i)}b_i^{E}
 \le d_Be^\kappa C_{q,r,s_0}(6s+1)^p2^{p-1}(p-1)!
      \frac{a_B}{(1-a_B)^p}.
 \tag{23}
\]

The power-series bound follows coefficientwise from
`n^(p-1) <= n(n+1)...(n+p-2)` and the binomial series, so it contains no
uncontrolled walk-count estimate.

Let `x=log(hat beta)`, `B=ceil(x^2)`, and keep the existing allowance
`delta=hat g^(11/5)=exp(-11x/10)`. Since
`rho <= exp(-1/4665600)`, a sufficient condition for a share `delta/N_0`
of this allowance is the following pair of explicit inequalities:

\[
 \frac{s}{4665600}\ge\kappa+\log162,
 \tag{24}
\]

\[
 \frac{s}{4665600}-(p+4)\log(6s+1)
 \ge\frac{11}{10}x
   +\log\!\left(N_0\,972\,2^{2p-1}(p-1)!C_{q,r,s_0}\right)+2\kappa.
 \tag{25}
\]

Indeed, (24) gives `a_B<=1/2`. In (23), use
`d_B<=12(6s+1)^4`, `(1-a_B)^(-p)<=2^p`, and
`a_B<=81 exp(kappa-s/4665600)` to obtain exactly the constant in (25).
For fixed `q,r,kappa,N_0`, these are finite entry requirements. To see
this without an asymptotic substitution, for `x>=1` use

\[
 s\ge x^2/6-1,\qquad6s+1\le x^2+2\le3x^2,\qquad\log x\le x.
\]

The left side of (25) is at least

\[
 \frac{x^2}{27993600}-\frac1{4665600}
 -(p+4)\log3-2(p+4)x.
 \tag{26}
\]

Choosing `x` to satisfy the explicit quadratic inequality obtained by
putting (26) above the right side of (25), together with (24), gives a
finite entry. This is the same adjustable late-entry architecture as
October's calendar. It does not prove that a previously fixed calendar
already pays the new entry requirement.

## 6. Established supplier and remaining obligations

For the actual bare centered ratio-3 operator in (1), the far determinant
has an exact real, gauge-invariant, local decomposition with connected
October support prices, a complex-germ derivative bound, the required
affine-Hessian cancellation on nonwrapping labels, explicit retained
vacuum/quadratic terms, and a finite entry threshold for any fixed share
of the regular allowance. This closes the **far regular-localization
subestimate** at this one-step Gaussian scope.

It does not prove all of W3 or `Lawful`/`Conv`:

- The actual thermal/block symmetry must supply the required `Moves`.
  A decomposition cannot give the functional a symmetry it does not have.
- The collected curvature quadratics must be matched to the actual
  permitted kinetic/loop parameters, with their full normalization.
- The masked complement needs a forced-family/large-field bound; this
  note keeps an exact unmasked decomposition and does not identify it
  with a completed `Rep`.
- `log <exp(-W_k)>_(M_k)` and the complete retained/original source
  hierarchy remain separate. The Gaussian determinant is only one
  factor in the actual body.
- The later actual quadratic operator, its complex gap, and the
  multi-substep mass/reference trajectory still need proof. The bare
  finite-range estimate is not silently iterated.

The rate `9/11` in note 16 is the **combined** gauge-plus-Majorana
one-loop slope. The separate fermion correction has relative magnitude
`2/11` and the opposite sign to the pure gauge term; this note makes no
new lattice slope-identification claim.

## 7. Reproduction

`verify_connected_far.py` uses exact rational matrices and integer torus
geometry. It checks the exact denominator/residue identity, block-word
trace expansion, gauge conjugation, the root-word bounds, and all collar
cover facts used above. A rational example has fine-entry absolute row
sum greater than one, while its grouped power has row sum below one.
The deliberately incorrect `s^(-1)log(1-T^s)` identity is rejected.
These checks are finite controls for this proof, not a substitute for
the analytic argument or a full lattice RG theorem.
