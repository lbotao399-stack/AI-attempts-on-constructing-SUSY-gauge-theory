# Complete original current conditioning through a signed bare-mass interval

**Date:** 29 November 2026, Asia/Shanghai. **Task:** cliff40-15; Issue 149;
PR 166. **Human owner:** Li Botao. **Authors:** ChatGPT, GPT-6 Astra Pro,
`/root/signed_conditioning`; the stronger Wilson disk estimate in section 3
was supplied by `/root` and independently checked by this author.
**Scientific input:** `a1045ef91d6461db42e1b38ee3d5e332fe348456`.

The complete current kernel remains coercive on a small negative-mass
interval. Its inverse has an explicit bound proportional to `log N` on
the prescribed coupling. The proof keeps the signed original gauge
integral and absorbs its bad-field contribution using the complete
absolute **source** law. It does not identify the original separated
Ward determinant or a tuned mass.

Every original link, Majorana variable, clover leaf, color, output
spinor, and antiperiodic temporal sign is retained. The route is theta
zero. The notation `Re` means the Hermitian part for a matrix and the
ordinary real part for a scalar. The bracket indexed by `x,y` below is
the entire spacetime matrix on the original four-spinor test fields.

## 1. Exact domain and conclusions

Use the constant and event parameters already defined in [3, section 4]
and [4, section 1]. For degree 26 their exact values are

\[
\begin{aligned}
c_{26}
&=\frac{2^{-254017}}
 {(9/4)\,256\,(12\cdot2^{25})\,53^4\,225\,2^5\,14}\\
&=\frac1{2^{254056}\,3^5\,5^2\,7\,53^4}
=\frac1{335542704525\cdot2^{254056}},\\
u&=c_{26}g^2,\qquad
\eta_N=N^4\exp(-u^{-2}),\qquad
R=\lceil u^{-1/2}\rceil .
\end{aligned}
\tag{1}
\]

The finite-lattice hypotheses are exactly

\[
\begin{gathered}
3\mid N,\quad N\ge36,\quad
\beta=4/g^2\ge4,\quad 2R+2<N,\quad 0<u\le1,\\
\eta_N\le\frac{u^2}{650},\qquad
\frac u2\le\frac1{2592},\qquad
-\frac u2\le m\le\frac1{2592}.
\end{gathered}
\tag{2}
\]

The subscript `abs` denotes the original Haar integral weighted by the
absolute oriented vacuum Pfaffian, divided by its own normalization
`Z_abs`. It is used as an intermediate positive law. The subscript `m`
always denotes the original signed physical normalization `Z_m`.

The physical contact is positive, with the explicit bound

\[
\boxed{
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
\ge
(1-2\eta_N)
\frac3{\exp(1)\pi\,2^{31}49^4\beta}>0 .}
\tag{3}
\]

For every original full spacetime spinor `xi`,

\[
\boxed{\begin{aligned}
\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)
&\ge
\frac3{\exp(1)\pi\,2^{36}49^4\beta}
 \sum_x\|\xi(x)\|^2,\\
\operatorname{Re}
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}
&\ge
\frac1{32}
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m I .
\end{aligned}}
\tag{4}
\]

In particular the complete integrated current has a full matrix inverse:

\[
\boxed{
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}^{-1}
\right\|
\le\frac{\exp(1)\pi\,2^{36}49^4\beta}{3}.}
\tag{5}
\]

Its inverse also satisfies the following disk in the **physical
contact normalization**:

\[
\boxed{
\left\|
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}^{-1}
 -16I
\right\|\le16.}
\tag{6}
\]

For the prescribed `g_N^2=1/log N`, a sufficient explicit tail for all
hypotheses in (2) is

\[
\boxed{
3\mid N,\qquad N\ge c_{26}^{-2},\qquad
-\frac{c_{26}}{2\log N}\le m\le\frac1{2592}.}
\tag{7}
\]

On this tail (5) becomes

\[
\boxed{
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}^{-1}
\right\|
\le\frac{\exp(1)\pi\,2^{38}49^4\log N}{3}.}
\tag{8}
\]

The tail in (7) is an exact, extremely large integer cutoff. It is not
a claim at every original regulator `N>=36`. The older nonnegative-mass
theorem [1,2] remains stronger on its own domain.

## 2. The original coefficient-uniform source event

Take the event `G` of [4, section 1]: every translated box of side
`2R` vertices is tiled by its `R^4` disjoint cubes with two vertices per
axis; fewer than `R^4/1016064` cubes may have internal free-boundary
covariant energy at most `14u`. The already proved localization and
conditional occupancy estimate gives the two separate statements

\[
U\in G\ \Longrightarrow\ \operatorname{Re}D_W(0)>uI,
\qquad
\Pr_{|J|}(G^c)\le\eta_N
\tag{9}
\]

for every nonzero complete polynomial source `J` with single-link
quaternion degree at most 26. The event is independent of its polynomial
coefficients. The second statement concerns the cube-occupancy event
itself, as proved in [3, sections 3--4; 4, section 1].

A full vacuum Pfaffian term uses at most twelve link-dependent entries
at a specified bond: each entry consumes one of the twelve original
Grassmann coordinates at each endpoint. An adjoint link entry is
quadratic in the fundamental quaternion. Thus the vacuum degree is at
most `12 times 2 = 24`. A clover is at most linear in that link; the
four-leaf sum preserves this degree. Consequently each of the following
full polynomials has degree at most `24+1+1=26`:

- the complete two-current Pfaffian minor paired with any original full
  spacetime spinor `xi` and followed by the original charge matrix `C`;
- the vacuum Pfaffian times the complete nonnegative squared row norm
  `sum_x xi(x)^dagger sum_j gamma(F^j(x)) gamma(F^j(x))^dagger xi(x)`;
- the vacuum Pfaffian times `sum_{j,mu<nu}(F^j_{mu nu}(0))^2`.

Sums over all sites, colors and full spinors change the coefficients,
not the single-link degree. Thus (9) is valid for each arbitrary full
spinor test, with the same constants and no extra factor from its
dimension. At an exterior configuration where a conditional polynomial
vanishes identically, its unnormalized conditional integral vanishes;
the inequalities remain valid without division. The same convention
applies to a source whose total absolute normalization is zero.

The original real Pfaffian congruence [1, equation (8)] holds at every
real mass. On `G`, the path from `m` to every larger real mass remains
invertible because `Re D_W(t)>u+t>=u/2`. Continuation from the positive
leading mass coefficient therefore fixes the original Pfaffian's
orientation to be positive on `G`. Its sign on `G^c` is retained.
The original partition and absolute partition obey

\[
0<(1-2\eta_N)Z_{\rm abs}\le Z_m\le Z_{\rm abs}.
\tag{10}
\]

The positive absolute normalization here can also be seen directly
from identity links: a zero of the free Dirac symbol requires all sine
terms to vanish; the antiperiodic temporal momentum is then `pi`, if
it exists, and its Wilson contribution is at least two. Thus there
is no zero for `|m|<=1/2592`; continuity provides a positive Haar-open
neighborhood. Equation (10) follows by applying (9) to the vacuum
polynomial and using positivity on `G`.

## 3. The complete Wilson disk gives a uniform good-field lower bound

The complete hopping identity of [1, equations (1)--(3)] preserves the
physical seam and all spinors. It gives

\[
\begin{aligned}
\|(m+4)I-D_W(m)\|&\le4,\\
D_W(m)^\dagger D_W(m)
&\le2(m+4)\operatorname{Re}D_W(m)-m(m+8)I .
\end{aligned}
\tag{11}
\]

For `-u/2<=m<=0` on `G`,

\[
\operatorname{Re}D_W(m)>uI+mI\ge -mI,
\tag{12}
\]

and `m+8>0`. Multiplying (12) by `m+8` and adding the first term in
(11) proves the stronger estimate

\[
\begin{aligned}
D_W(m)^\dagger D_W(m)
&\le(3m+16)\operatorname{Re}D_W(m)\\
&\le16\operatorname{Re}D_W(m),\\
\operatorname{Re}D_W(m)^{-1}&\ge\frac1{16}I .
\end{aligned}
\tag{13}
\]

The last line is congruence by the full inverse, using
`Re D_W^{-1}=D_W^{-dagger}(Re D_W)D_W^{-1}`. No normality is used.
For `0<=m<=1/2592`, the full disk proof in [1, equations (4)--(5)]
gives `Re D_W(m)^{-1}>=I/(m+8)>I/16` on the same good event.
Consequently throughout (2),

\[
\boxed{
U\in G:\qquad
\operatorname{Re}D_W(m)^{-1}\ge\frac1{16}I,
\qquad \|D_W(m)^{-1}\|\le\frac2u.}
\tag{14}
\]

The second inequality uses `Re D_W(m)>uI/2`. There is no inverse
claim on the complementary fields; their sources stay polynomial.

## 4. Complete source absorption and the actual normalization

For this section `J` is precisely the complete original two-current
minor paired with `xi`, current first and probe second, followed by
`C`. Its exact Wick value on `G` is the positive vacuum Pfaffian
times

\[
\sum_{x,y}\xi(x)^\dagger\sum_{j,k}
 \gamma(F^j(x))(D_W(m)^{-1})^{jk}_{xy}
 \gamma(F^k(y))^\dagger\xi(y).
\tag{15}
\]

This ordering and sign are the original Majorana calculation
[1, equations (11)--(12)]. Applying (14) to all its color-spinor
rows, its real part is at least `1/16` times the full squared row
norm, whereas its absolute value is at most `2/u` times that norm.

Apply (9) to this complete `J` itself. With every integral below
using the original product Haar measure,

\[
\begin{aligned}
\int_{G^c}|J|e^{-S_W/g^2}\,\mathrm dU
&\le\frac{\eta_N}{1-\eta_N}
      \int_G|J|e^{-S_W/g^2}\,\mathrm dU\\
&\le\frac{2\eta_N}{u(1-\eta_N)}
 \int_G\sum_x\xi(x)^\dagger
  \sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger\xi(x)
  \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
  e^{-S_W/g^2}\,\mathrm dU .
\end{aligned}
\tag{16}
\]

Apply (9) a second time, now to the squared-row-weighted vacuum
polynomial of section 2. Positivity of the row norm and of the
Pfaffian on `G` gives

\[
\begin{aligned}
&\int_G\sum_x\xi(x)^\dagger
 \sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger\xi(x)
 \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
 e^{-S_W/g^2}\,\mathrm dU\\
&\qquad\ge(1-\eta_N)Z_{\rm abs}
 \sum_x\xi(x)^\dagger
  \left\langle\sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger
  \right\rangle_{\rm abs}\xi(x).
\end{aligned}
\tag{17}
\]

The original full Clifford identity [1, equation (14)] retains its
pseudoscalar term before integration. The absolute Pfaffian law is
invariant under the same spatial reflection and translations, so the
pseudoscalar expectation is zero and the scalar is independent of
the site. Exactly,

\[
\left\langle\sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger
 \right\rangle_{\rm abs}
=\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
 \right\rangle_{\rm abs}I_4 .
\tag{18}
\]

Subtract the absolute complementary contribution (16) from the real
good-field contribution bounded by (14). The resulting good-field
coefficient is positive under (2), so (17)--(18) give

\[
\begin{aligned}
&\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)\\
&\quad\ge\frac{Z_{\rm abs}}{Z_m}
 \left[\frac{1-\eta_N}{16}-\frac{2\eta_N}{u}\right]
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
 \right\rangle_{\rm abs}\sum_x\|\xi(x)\|^2,\\
\frac{1-\eta_N}{16}-\frac{2\eta_N}{u}
&\ge\frac1{16}-\frac{u^2}{10400}-\frac{u}{325}
 \ge\frac{617}{10400}>\frac1{32}.
\end{aligned}
\tag{19}
\]

This is an inequality for the actual signed source divided by `Z_m`.
No comparison of `|J|` with the modulus of its signed integral has
been assumed. The real-part lower bound on the entire good set is
what makes absorption possible here.

The degree-24 conditional angular proof [2, sections 1--2] applies
unchanged to the absolute vacuum polynomial at any real mass. That
proof uses the absolute conditional polynomial throughout. Its only
nonnegative-mass specialization was the identification of this law
with the physical probability. Retaining the absolute label gives

\[
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
 \right\rangle_{\rm abs}
\ge\frac3{\exp(1)\pi\,2^{31}49^4\beta}.
\tag{20}
\]

Since `Z_abs/Z_m>=1`, equations (19)--(20) prove the first line of
(4). Its positive least singular-value bound proves (5).

Apply (9) to the full scalar-curvature-weighted vacuum polynomial.
Using its degree 26 and preserving the sign on `G^c` yields

\[
\begin{aligned}
&(1-2\eta_N)\frac{Z_{\rm abs}}{Z_m}
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
 \right\rangle_{\rm abs}\\
&\qquad\le
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
 \le\frac{Z_{\rm abs}}{Z_m}
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
 \right\rangle_{\rm abs}.
\end{aligned}
\tag{21}
\]

The left inequality with (20) proves (3). The right inequality with
(19) proves the physical-contact-normalized second line of (4).
Divide that line by its strictly positive physical contact, multiply
by the full inverse on the right and its adjoint on the left, and
expand the square. The resulting inequality is

\[
\begin{aligned}
&\left(
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}^{-1}
 -16I\right)^\dagger\\
&\quad\cdot\left(
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}^{-1}
 -16I\right)\le256I .
\end{aligned}
\tag{22}
\]

This proves (6), including the original signed normalization.

## 5. Exact verification of the running-coupling tail

The constant (1) satisfies `c_26<1/2592<1/16`. If `N>=c_26^{-2}`,
then `N>=256`, `log N>5`, and `1/c_26<=sqrt N`. The elementary
inequality `log N<=sqrt N` for `N>=1` gives

\[
\begin{aligned}
R&=\left\lceil\sqrt{\frac{\log N}{c_{26}}}\right\rceil
 \le\sqrt N+1,\\
2R+2&\le2\sqrt N+4<N,\\
0<u&=\frac{c_{26}}{\log N}<c_{26}<\frac1{2592}.
\end{aligned}
\tag{23}
\]

For completeness `log N>5` follows from `exp(1)<3` and
`exp(5)<243<256`; the minimum of `sqrt N-log N` occurs at `N=4`
and is positive. Since `(log N)/c_26^2>8`,

\[
\begin{aligned}
\eta_N
&=\exp\left[4\log N-\frac{(\log N)^2}{c_{26}^2}\right]\\
&\le\exp\left[-\frac{(\log N)^2}{2c_{26}^2}\right]
\le\frac{8c_{26}^4}{(\log N)^4}
\le\frac{c_{26}^2}{650(\log N)^2}=\frac{u^2}{650}.
\end{aligned}
\tag{24}
\]

The middle inequality uses `exp(s)>=s^2/2` for the displayed positive
exponent; the last uses `(log N)^2/c_26^2>25 times 256=6400>5200`.
This proves every hypothesis in (2) on (7). Substituting
`beta=4 log N` into (5) proves (8), without execution of a large
finite lattice integral.

## 6. Exact scope of the extension

The negative interval has width `c_26/(2 log N)`. Its relation to
the inherited vacuum constant is exactly

\[
\frac{c_{26}}{c_{24}}=
\frac{49^4}{4\,53^4}=
\frac{5764801}{31561924}<\frac14 .
\tag{25}
\]

It lies within the older bare-mass interval where the full odd thermal
probability and the covered odd correlations at macroscopic separation
vanish faster than every inverse power [4, section 5]. Thus the new
bound is compatible with a finite full-kernel inverse coming from its
diagonal contact. It does not give a lower value for the original
separated current `c_2(N/3)`, a sign of the complete mixed Ward
numerator, nonvanishing of `delta_N`, or admissible tuned masses.

The coefficient-uniform estimate (9) alone compares the bad part of
an absolute source with its good absolute part. Its use in (19)
succeeds because (14) supplies a positive real-part comparison for
the **complete** current. A corresponding ordered comparison for the
complete original separated Ward numerator is still required.

## Immutable sources

All source paths below already occur at the scientific input commit;
`source_registry.json` records their bytes and SHA-256 values.

1. [Full spacetime current coercivity](../../b08_ordered_current_20261129/physical/full_spacetime_current_coercivity.md),
   especially equations (1)--(5), (8)--(15), (18a) and section 5.
2. [Explicit full-current inverse bound](../../b08_ordered_current_20261129/contact/explicit_full_current_inverse_bound.md),
   especially the degree-24 conditional law and all-six-plane proof.
3. [Original conditional angular density and source occupancy](../../b08_ordered_current_20261129/contact/inputs/conditional_angular_density.md),
   sections 1, 3 and 4; historical commit
   `7a44ebc9390f7c99a4be9e8adf090a20d219eef2`.
4. [Original local gauge marginal and source absorption](../../b08_weighted_current_20261129/moments/inputs/historical_local_gauge_marginal.md),
   sections 1, 3 and 5; historical commit
   `ecf4bf18270a3bc73b8352c063baa08c694e0895`.
