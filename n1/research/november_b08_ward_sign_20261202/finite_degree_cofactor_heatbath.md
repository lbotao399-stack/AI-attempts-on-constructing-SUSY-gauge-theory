# Explicit conditional tails for the complete original cofactor

2 December 2026. Human operator: Li Botao. Calculation: ChatGPT,
GPT-6 Astra Pro, `/root/mass_bracket`, with the normalized heatbath
and center-invariance arguments from `/root` and the sharper Legendre estimate from
`/root/rg_supplier`. Original Wilson–Majorana B08, Issue 150.

## 1. Statement on the original gauge variables

Freeze every original gauge link except \(U_e\). Write \(S\) for the sum
of its six oriented fundamental staples, with the convention of the
pinned [Wilson staple-deficit calculation][staples]. The normalized
conditional **pure Wilson** integral has density

\[
\frac{e^{\beta\langle U_e,S\rangle_{\mathbb R^4}}\,dU_e}
     {\int_{SU(2)}e^{\beta\langle U_e,S\rangle_{\mathbb R^4}}\,dU_e},
\qquad |S|\le6,\qquad \beta\ge0,
\tag{1}
\]

where \(dU_e\) is normalized Haar measure. The original signed
Pfaffian or entire source cofactor remains in the inserted polynomial.
No positivity of that polynomial is assumed.

Let \(p\) be the complete original inserted polynomial, with the frozen
exterior understood. The following table gives an explicit multiplier:
its last column times the average of \(\|p\|\) in (1) bounds
\(\sup_{U_e}\|p(U_e)\|\). For a scalar reading the norm is absolute
value; for the complete spinor or cofactor array it may be any fixed
norm independent of \(U_e\). There is no factor depending on the
dimension of that array.

| Original full insertion | Maximum quaternion degree on one link | Multiplier for its conditional mean norm |
|---|---:|---:|
| Vacuum Pfaffian, or any entire Berezin coefficient with gauge-independent external rows | 4 | \(65880000(1+\beta\lvert S\rvert)^2\) |
| Complete separated two-clover Ward row, or the undivided two-history Ward determinant on a link in its own history | 5 | \(293848201101312(1+\beta\lvert S\rvert)^5\) |
| Complete separated native heavy-spin residual at \(m=-1/2\), including its curvature-difference terms | 7 | \(2124002364883992576(1+\beta\lvert S\rvert)^7\) |
| Absolute square of the degree-four reading | 8 | \(821780121600(1+\beta\lvert S\rvert)^4\) |
| Absolute square of the complete degree-five reading | 10 | \(666671827263313579868160(1+\beta\lvert S\rvert)^{10}\) |
| Absolute square of the complete degree-seven residual | 14 | \(7182660701377865895493616271360(1+\beta\lvert S\rvert)^{14}\) |

The squared readings include all cross terms. The same doubling of
degree holds for the squared Hilbert norm of the complete vector
reading. The nonsquared vector statement does not require a Hilbert
norm.

The first and fourth rows use the exact invariance of every original
adjoint hopping coefficient under \(U_e\mapsto -U_e\). Section 4.1
retains both terms of that coefficient and proves the sharper powers
two and four. The full clover readings in the other rows require no
such invariance.

For the two-clover and native residual rows, the clocks are the
original \(t=N/3\), with \(3\mid N\), \(N\ge36\), including the
centered derivative cuts \(t\pm1\). The first, second, fourth and
fifth rows hold at every real bare mass: mass changes coefficients,
not their link degree. The third and sixth rows refer to the native
identity at \(m=-1/2\). All bounds include zero and negative
Pfaffians. If the entire inserted polynomial vanishes identically
on a conditional fiber, the unnormalized inequality reads \(0\le0\).
Otherwise its conditional mean norm is strictly positive.

In particular, the degree-five statement is the explicit inequality

\[
\boxed{
\begin{aligned}
&\sup_{U_e}|p(U_e)|\,
 \int e^{\beta\langle U_e,S\rangle}\,dU_e\\
&\qquad\le
293848201101312(1+\beta|S|)^5
 \int |p(U_e)|e^{\beta\langle U_e,S\rangle}\,dU_e.
\end{aligned}}
\tag{2}
\]

Neither (2) nor the other rows divides by the signed conditional
integral of \(p\).

## 2. Exact full-source degree count

The [complete hopping calculation][cubature] expands the original
one-link hopping exponential through its ordered Grassmann
coefficients. After the fixed endpoint spin maps, its two rank-one
spin copies have one-particle matrix
\(\operatorname{Ad}U_e\oplus\operatorname{Ad}U_e\).
Its coefficients are entries of the full exterior powers of these
two copies. For a three-dimensional rotation, exterior degrees zero
and three are the constant scalar; degrees one and two are the
rotation and its oriented dual. Thus every coefficient has degree
at most two in \(\operatorname{Ad}U_e\), hence at most four in the
fundamental quaternion coordinates. Integrating all other fermions
and summing all terms preserves this bound. This includes every
entire cofactor and does not require a background inverse.

The first and fourth table rows also cover every finite ordered
collection of mass derivatives and left- or right-invariant gauge
derivatives of these original cofactor polynomials. Mass
differentiation changes only their coefficients. The invariant
gauge derivatives are linear quaternion vector fields: the
derivative lowers polynomial degree by one and its linear
coefficient raises it by one. They therefore preserve the degree
bound and the exact identity \(p(U_e)=p(-U_e)\), including after
any finite ordering of such operations. A finite array of the
resulting complete coefficients has the same norm estimate, with
no factor counting its entries. This assertion concerns the
undivided cofactor polynomial. A derivative of the Wilson
exponential, or an additional gauge-dependent external factor,
requires counting the degrees of those additional factors.

A fundamental clover leaf is linear in each of its four distinct
oriented links. Its inverse links are also linear in the real
quaternion coordinates. At the separated original clocks the two
clover supports have no common edge, including the centered
derivative cuts. Each link therefore acquires at most one additional
fundamental occurrence. All four leaves, all planes, all spatial
sites, and the full spinor output remain in the polynomial. The two
histories in the undivided determinant have independent gauge
variables. Consequently the degree in a link of either history is
at most five. The [running-stiffness calculation][running] already
proves this five/ten count for the complete determinant and its
square.

For the exact [native residual][native], retain its equations (6)
and (8), multiplied by the entire original Pfaffian cofactor. In
the temporal-factor times spatial-Wilson–Dirac term, each summand
has at most one temporal transport and one spatial transport. They
use links of different directions. A fixed link therefore occurs
in at most one of these added adjoint transports, contributing
quaternion degree at most two.

There is an exact contraction in the curvature-difference term:

\[
\sum_a\gamma((T_0F)^a)(T_0\lambda)^a
=\sum_a\gamma(F^a(x+\hat0))\lambda^a(x+\hat0),
\tag{3}
\]

where the shifted spinor on the right is evaluated in its original
antiperiodic extension. The two adjoint transports cancel by their full color
orthogonality. The remaining term
\(\sum_a\gamma(F^a)(T_0\lambda)^a\) has just one added adjoint
transport. The backward difference has the same exact cancellation.
The second original source clover remains disjoint from these
supports at all admitted clocks. Thus the entire residual has
degree at most \(4+1+2=7\) per link. The residual's exact contact
support is \(\{0,1,-1\}\); it is disjoint from the stated source
clocks and vanishes there. No such contact is discarded at
coincident or adjacent clocks: the seven/fourteen assertion is
restricted to the separated clocks above.

All these arguments apply before signed gauge integration. Squaring
the complete polynomial gives degrees eight, ten and fourteen,
including every interference term. A fixed norm on a complete
cofactor array can be used directly in the estimate below without
expanding its spinor indices.

## 3. Normalized heatbath mass on an explicit coordinate cube

Rotate the quaternion coordinates so the staple sum points along
the scalar coordinate. This preserves Haar measure and polynomial
degree. At zero staple sum choose any such frame. In this section
the existing one-link stiffness is \(s=\beta|S|\).

The stereographic coordinate \(x\in\mathbb R^3\) gives the unit
quaternion and normalized Haar measure

\[
U(x)=\left(\frac{1-|x|^2}{1+|x|^2},
                \frac{2x}{1+|x|^2}\right),
\qquad
dU=\frac4{\pi^2}(1+|x|^2)^{-3}\,dx.
\tag{4}
\]

The omitted point follows by continuity. In the notation of the
staple source, the scalar normalization after removing \(e^s\) is

\[
J(s)=\int e^{-s(1-u_0)}\,dU
 =\frac2\pi\int_0^2 e^{-sy}\sqrt{y(2-y)}\,dy.
\tag{5}
\]

For \(0\le s\le1\), \(J(s)\le1\le3(1+s)^{-3/2}\).
For \(s\ge1\), integration of the gamma density gives

\[
J(s)\le\frac{2\sqrt2}{\pi}
\int_0^\infty e^{-sy}y^{1/2}\,dy
=\sqrt{\frac2\pi}\,s^{-3/2}
\le3(1+s)^{-3/2},
\tag{6}
\]

since \(4/\sqrt\pi<3\). Thus the last bound holds at every
nonnegative stiffness.

Take the coordinate cube

\[
x=ru,\qquad u\in[-1,1]^3,\qquad
r^2=\frac1{6(1+s)}.
\tag{7}
\]

On it, \(|x|^2\le1/[2(1+s)]\le1/2\), so

\[
\frac4{\pi^2}(1+|x|^2)^{-3}\ge\frac{32}{27\pi^2},
\qquad
s(1-u_0)=\frac{2s|x|^2}{1+|x|^2}\le1.
\tag{8}
\]

Combining (6)–(8), including the Jacobian \(r^3\), yields the
following **normalized** conditional lower bound:

\[
\frac{\int \|p(U)\|e^{su_0}\,dU}
     {\int e^{su_0}\,dU}
\ge
\frac{16}{243\sqrt6\,\pi^2 e}
\int_{[-1,1]^3}\|p(U(ru))\|\,du.
\tag{9}
\]

The factor \((1+s)^{3/2}\) from normalized heatbath density
cancels the cube volume \((1+s)^{-3/2}\). This cancellation is
why the final power is the polynomial degree itself.

## 4. Exact polynomial reconstruction without a dimension factor

For this proof, \(\deg p\) means its actual upper bound on total
degree in the four real quaternion coordinates. We may use any of
the six certified degree bounds in the table. Multiplying the
composed polynomial in (4) by \((1+|x|^2)^{\deg p}\) gives an
ordinary vector-valued polynomial in \(x\) of total degree at most
\(2\deg p\).

Use the usual Legendre polynomials, normalized to one at one. Their
orthogonality on \([-1,1]\) has squared norm \(2/(2j+1)\).
Their integral representation gives the exact growth bound

\[
|\operatorname{Legendre}_j(z)|
\le
\begin{cases}
1,& |z|\le1,\\
2^j|z|^j,& |z|\ge1.
\end{cases}
\tag{10}
\]

Indeed for real \(z\ge1\), the representation integrates
\((z+\sqrt{z^2-1}\cos\theta)^j\) over \([0,\pi]\) with
weight \(1/\pi\); its absolute value is at most \((2z)^j\).
For \(|z|\le1\), the same polynomial identity uses
\(i\sqrt{1-z^2}\), whose integrand has modulus at most one.
Parity gives the negative real case.

Expand the complete polynomial
\((1+r^2|u|^2)^{\deg p}p(U(ru))\) in the tensor products of
these Legendre polynomials. Only triples with total degree at most
\(2\deg p\) occur. By orthogonality and the triangle inequality,
the norm of its coefficient at the triple \((j_1,j_2,j_3)\)
is at most

\[
\frac{(2j_1+1)(2j_2+1)(2j_3+1)}8
\int_{[-1,1]^3}
 (1+r^2|u|^2)^{\deg p}\|p(U(ru))\|\,du.
\tag{11}
\]

The argument uses the norm on the whole coefficient vector and
introduces no spinor component sums. By (10), \(r\le1\), and
\(j_1+j_2+j_3\le2\deg p\), every corresponding tensor
polynomial at \(x/r\), divided by \((1+|x|^2)^{\deg p}\),
has absolute value at most

\[
4^{\deg p}r^{-2\deg p}.
\tag{12}
\]

For (12), each factor in (10) is bounded by
\(2^{j_i}r^{-j_i}\max(1,|x_i|^{j_i})\), and
\(\prod_i\max(1,|x_i|^{j_i})
\le(1+|x|^2)^{(j_1+j_2+j_3)/2}\).

The total coefficient weight is evaluated by

\[
\begin{aligned}
&\sum_{j_1+j_2+j_3\le 2\deg p}
 (2j_1+1)(2j_2+1)(2j_3+1)\\
&\hspace{12mm}=
\sum_{j=0}^3\binom3j\binom{2\deg p-j+6}{6}.
\end{aligned}
\tag{13}
\]

To verify (13), the generating series for the cumulative left
side is \((1+z)^3/(1-z)^7\), since
\(\sum_{j\ge0}(2j+1)z^j=(1+z)/(1-z)^2\).
This is an exact finite coefficient identity.

On the cube in (7),
\((1+r^2|u|^2)^{\deg p}\le(3/2)^{\deg p}\).
Insert (9), (11)–(13), and
\(r^{-2\deg p}=[6(1+s)]^{\deg p}\). The full bound is

\[
\begin{aligned}
\sup_U\|p(U)\|
\le{}&
\frac{243\sqrt6\,\pi^2 e}{128}\,
36^{\deg p}(1+s)^{\deg p}
\left[\sum_{j=0}^3\binom3j\binom{2\deg p-j+6}{6}\right]\\
&\quad\cdot
\frac{\int\|p(U)\|e^{su_0}\,dU}{\int e^{su_0}\,dU}.
\end{aligned}
\tag{14}
\]

The numerical prefactor satisfies the strict rational estimate

\[
\frac{243\sqrt6\,\pi^2 e}{128}
<\frac{243(5/2)\,10\,3}{128}
=\frac{18225}{128}<144.
\tag{15}
\]

Here \(\sqrt6<5/2\), \(\pi^2<10\), and \(e<3\).
The integer weights in (13) at degrees \(4,5,7,8,10,14\) are
respectively

\[
11385,\quad33748,\quad188224,\quad380817,\quad1266265,
\quad8122465.
\tag{16}
\]

Multiplying each by \(144\) and the corresponding power of \(36\)
gives the general bound for that degree, including the displayed
degree-five, seven, ten and fourteen constants. The first and
fourth rows of the table have the further exact improvement below.
A zero polynomial requires no reconstruction or division; it
satisfies the unnormalized result directly.

### 4.1. Sharper powers for the complete adjoint cofactor and its square

Every original hopping coefficient depends on \(U_e\) only through
its adjoint rotation. Therefore its complete polynomial obeys
\(p(U_e)=p(-U_e)\), at every bare mass and exterior. Its squared
absolute value or squared Hilbert norm has the same invariance.
The following calculation uses that identity without deleting any
part of the polynomial.

For a degree-four original coefficient, use the northern
hemisphere coordinate
\[
U=(\sqrt{1-|y|^2},y),\qquad
dU=\frac{dy}{2\pi^2\sqrt{1-|y|^2}} .
\tag{16a}
\]
Reducing each even power of the scalar coordinate by the unit-sphere
identity writes the complete polynomial as the sum of an even
polynomial of degree at most four in \(y\), and
\(\sqrt{1-|y|^2}\) times an odd polynomial of degree at most three
in \(y\). Both polynomials are retained. The first is exactly the
half-sum of the readings at \(y\) and \(-y\); the second times
\(\sqrt{1-|y|^2}\) is their half-difference.

On the cube \(y=ru\) with the radius in (7), the integral of the
norm of the even polynomial is at most the cube integral of
\(\|p\|\); the integral of the norm of the odd polynomial is at
most \(\sqrt2\) times that same integral, since
\(\sqrt{1-|y|^2}\ge1/\sqrt2\). These two statements follow by
the triangle inequality and the symmetry \(u\mapsto-u\).

The coefficient reconstruction (10)–(11), now applied to these two
ordinary polynomials on the unit ball, gives respectively the
global multipliers \(2\cdot553\,r^{-4}\) and
\(\sqrt2\cdot190\,r^{-3}\). Here the cumulative weights for
degrees four and three are \(553\) and \(190\), obtained from the
same exact identity (13) with the respective total-degree cutoff.
This bounds both hemispheres, since the absolute value of the
scalar coordinate is at most one. As \(\sqrt2r\le1/\sqrt3<3/5\),
\[
\sup_U\|p(U)\|
\le1220\,r^{-4}
\int_{[-1,1]^3}\|p(\sqrt{1-r^2|u|^2},ru)\|\,du .
\tag{16b}
\]

The normalized heatbath density has a stronger cube estimate in
this chart. On the cube,
\(s(1-\sqrt{1-|y|^2})\le1/2\) and
the Haar density in (16a) is at least \(1/(2\pi^2)\). Using (6)
and \(r^3=[6(1+s)]^{-3/2}\) therefore gives
\[
\begin{aligned}
&\int_{[-1,1]^3}
\|p(\sqrt{1-r^2|u|^2},ru)\|\,du\\
&\quad\le36\sqrt6\,\pi^2\sqrt e\,
\frac{\int\|p(U)\|e^{su_0}\,dU}{\int e^{su_0}\,dU}
<1500\,
\frac{\int\|p(U)\|e^{su_0}\,dU}{\int e^{su_0}\,dU}.
\end{aligned}
\tag{16c}
\]
For the strict constant, \(e<87/32<25/9\), so
\(\sqrt e<5/3\); together with \(\sqrt6<5/2\) and \(\pi^2<10\)
this gives \(36\sqrt6\pi^2\sqrt e<1500\).
The bound on \(e\) follows from its series through order three
and the remaining geometric bound
\(\sum_{j=4}^{\infty}1/j!< (1/24)/(1-1/5)=5/96\).

Combining (16b)–(16c) and \(r^{-4}=36(1+s)^2\) proves
\[
\boxed{\sup_U\|p(U)\|
\le65880000(1+s)^2
\frac{\int\|p(U)\|e^{su_0}\,dU}{\int e^{su_0}\,dU}.}
\tag{16d}
\]

For the complete degree-eight square, the same exact decomposition
has even degree at most eight and odd degree at most seven. The
cumulative weights are \(11385\) and \(6084\).
The two reconstruction multipliers sum to at most
\[
\left[32\cdot11385+\frac35\,16\cdot6084\right]r^{-8}.
\tag{16e}
\]
Multiplying (16e) by \(1500\cdot6^4(1+s)^4\) yields precisely
\(821780121600(1+s)^4\). This proves the fourth table row, again
with the full polynomial and every cross term retained.

## 5. Conditional tails with the complete original absolute cofactor

Use the original nonnegative staple deficit

\[
D_e=|S|-\langle U_e,S\rangle_{\mathbb R^4}.
\tag{17}
\]

The pure Wilson exponential moment has the exact uniform bound

\[
\frac{\int e^{\beta D_e/2}
          e^{\beta\langle U_e,S\rangle}\,dU_e}
     {\int e^{\beta\langle U_e,S\rangle}\,dU_e}
=\frac{J(\beta|S|/2)}{J(\beta|S|)}
\le2\sqrt2.
\tag{18}
\]

For positive stiffness, substitute \(z=sy\) in (5):

\[
s^{3/2}J(s)
=\frac2\pi\int_0^\infty e^{-z}z^{1/2}
       (2-z/s)_+^{1/2}\,dz.
\tag{19}
\]

The integrand increases with \(s\), proving (18). At \(s=0\)
the ratio in (18) is one. This also covers a zero staple sum.

Consequently, for every nonnegative threshold \(\delta\), the
following inequality is valid at every fixed exterior:

\[
\boxed{
\begin{aligned}
&\int_{D_e\ge\delta}|p(U_e)|
                   e^{\beta\langle U_e,S\rangle}\,dU_e\\
&\quad\le
\min\!\left\{1,
 2\sqrt2\,293848201101312(1+6\beta)^5e^{-\beta\delta/2}
\right\}
\int |p(U_e)|e^{\beta\langle U_e,S\rangle}\,dU_e
\end{aligned}}
\tag{20}
\]

for the complete degree-five Ward polynomial. Replace the displayed
integer and power by the corresponding row of the table to obtain
the other five cases. The same inequality holds with the fixed norm
of the entire spinor or cofactor array in place of absolute value.
One may use the sharper exterior-dependent factor
\((1+\beta|S|)^5\) in (20).

To prove (20), first bound the numerator by \(\sup|p|\) times
the pure Wilson tail integral. Apply (18) and Markov's inequality
to that tail, and then apply (2) to replace the supremum by the
conditional mean of \(|p|\). The other upper bound, one, follows
from the inclusion of the integration domains. This proof retains
all zeros of the original Pfaffian and all cancellations inside
the original polynomial before its absolute value is taken.

If the denominator in (20) is nonzero, dividing gives an actual
conditional probability for the original **absolute-cofactor**
density. The unnormalized inequality remains valid when the
conditional polynomial vanishes identically. Such zero fibers
carry no weight in any nonzero global absolute-cofactor integral.

For several selected links sharing no plaquette, their staple
deficit events are measurable in the exterior of every other
selected link. Successive conditioning therefore gives the product
of the corresponding factors in (20) for simultaneous deficit
events under the complete global absolute-cofactor density. This
uses neither independence of the cofactor nor factorization of its
source rows. It also applies to separate links in the two original
histories.

At the prescribed stiffness \(\beta=4\log N\), the explicit
one-link factor in the degree-five row is

\[
\min\!\left\{1,
2\sqrt2\,293848201101312(1+24\log N)^5N^{-2\delta}
\right\}.
\tag{21}
\]

The native degree-seven residual has the corresponding factor

\[
\min\!\left\{1,
2\sqrt2\,2124002364883992576(1+24\log N)^7N^{-2\delta}
\right\}.
\tag{22}
\]

For a fixed physical coupling parameter \(K>0\) and
\(\beta=4\log N/K\), replace (24\log N) by
\(24\log N/K\) and (N^{-2\delta}) by
\(N^{-2\delta/K}\). The single-link constants contain no
lattice volume, inverse fermion gap, or source-normalization ratio.

## 6. What is new and the remaining signed comparison

The [angular inverse-moment theorem][inverse] already proves a
qualitative finite-degree lower bound for the absolute vacuum
Pfaffian under Haar, and the [physical Ward heat baths][heatbaths]
use it relative to a repaired reference configuration. Choosing a
maximizing reference gives a qualitative route to polynomial
heatbath comparison. The hopping degrees and the original
five/ten Ward count are also inherited from the cited cubature
sources.

The new result is the explicit reconstruction constant for the
complete cofactor, its full spinor or cofactor-array version, the
sharper powers two and four for its center-invariant readings, the
seven/fourteen native residual count, and the normalized
absolute-cofactor staple tail (20) with exact Chernoff constant
\(2\sqrt2\). It requires neither a nonzero reference Pfaffian
nor a positive-mass auxiliary determinant. It holds directly for
the original finite polynomial at negative mass.

The deficit in (17) measures loss relative to the conditional
Wilson optimum. It is not an individual plaquette defect. For
three staples \(+I\) and three staples \(-I\), \(S=0\) and
\(D_e=0\) for every link even though some incident plaquettes
remain rough; this exact exterior is already exhibited by the
staple source. Thus (20) alone does not establish plaquette
admissibility.

Moreover, the normalization in (20) is the integral of the absolute
complete cofactor. It is not the signed current two-point
normalization after the original thermal propagation. A comparison
between those normalizations, or a sufficient signed remainder
estimate, is still required to infer
\(P_N(-1/2,4\log N)<0\). The theorem establishes no such
sign and requests no score credit.

The exact arithmetic replay is
`verify_absolute_cofactor_tail.py`, with receipt
`absolute_cofactor_tail_receipt.json`. Its finite polynomial and
rational checks supplement the analytic argument above; they do
not evaluate the full signed gauge integral. The immutable source
registry is `finite_degree_cofactor_heatbath_sources.json`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/mass_bracket`.

[staples]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/rg/FINE_WILSON_STAPLE_DEFICIT_TAILS.md
[cubature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_wilson_link_cubature.md
[running]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/running_stiffness_ward_cubature.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/angular_physical_inverse_moments.md
[heatbaths]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b60044d8e748ff2e07d1adbd28cc37a30a53533a/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_ward_heat_baths.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
