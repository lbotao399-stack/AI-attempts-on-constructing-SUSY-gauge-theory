# Complete local cubic response and two endpoint differences

27 November 2026, UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.
Issue149 / `cliff40-15`, original Wilson–Majorana B08, PR166.
Scientific parent: `e73b5f462ca661f3fee0d7b365915e79d7c921d9`.
Inspected main: `d752d60d42443378ada25f04e6d5d80e5b13b9bc`.
The change of main adds the original E07 inventory; it does not close B08.

## 1. Proved supplier and exact domain

Keep the original fine Wilson operator at identity links, all four
spinor and three color coordinates, every spatial momentum, and the
original antiperiodic temporal boundary condition. Every expectation
below is the normalized Gaussian integral over **all** original fine
Majorana generators. The source is the original point-split cubic
term of the action defect, evaluated at identity links, with its
unchanged coefficient \(1/\beta=g^2/4\).

The first result requires

\[
3\mid N,\qquad N\ge12,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad N|m|\le M,
\quad M\ge0.
\tag{1}
\]

For \(j=0,1,2\), the complete four-by-four source matrix satisfies

\[
\boxed{\begin{aligned}
N^{8-j}\sum_{\boldsymbol x}
\left\|\partial_m^j
\left\langle B_{\rm cubic}(1;t,\boldsymbol x)
B_{\rm cubic}(1;0)^T\right\rangle_{\rm Gaussian,m}
\right\|_{\rm coefficients}
\le{}&
\frac{41917575375528270794695093411381248}{\beta^2}
\,j!4^j(1+M)^2\\
&\times e^{-N|\log(1+m)|/4}.
\end{aligned}}
\tag{2}
\]

The coefficient norm sums all sixteen source-matrix entries. It also
bounds either original charge trace. The constants are conservative;
the new content is the exact two-difference gain, the complete
mass response, and the retention of the spatial-zero thermal mode.
At \(m=0\), (2) is a polynomial bound with no positive exponential
decay rate.

A second result, on the whole signed cap and for \(3\mid N\),
\(N\ge6\), bounds the full four-dimensional sum of the source
correlation and its **absolutely summed local mass responses**.
For zero, one and two mass insertions, respectively, its bounds are

\[
\boxed{
\frac{1344^2}{\beta^2}
\left\{
97\,2^{27}3^{27},\quad
101\,2^{47}3^{33},\quad
323\,2^{67}3^{38}
\right\}.}
\tag{3}
\]

The original local mass density at a site \(z\) is
\(\lambda_z^TC\lambda_z/2\), with all twelve local generators.
For the first response, the quantity summed over every \(x,z\) is
the coefficient norm of

\[
-\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T
\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
+\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T\right\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle.
\tag{4}
\]

For the second response, sum over every \(x,z,w\) the coefficient
norm of

\[
\begin{aligned}
&\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T
\frac{\lambda_z^TC\lambda_z}{2}
\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&-\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T
\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
\left\langle\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&-\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T
\frac{\lambda_w^TC\lambda_w}{2}\right\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle\\
&-\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T\right\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}
\frac{\lambda_w^TC\lambda_w}{2}\right\rangle\\
&+2\left\langle B_{\rm cubic}(1;x)B_{\rm cubic}(1;0)^T\right\rangle
\left\langle\frac{\lambda_z^TC\lambda_z}{2}\right\rangle
\left\langle\frac{\lambda_w^TC\lambda_w}{2}\right\rangle.
\end{aligned}
\tag{5}
\]

Thus (3) controls local insertions before their spatial sums can
cancel. Every coincidence \(x=0\), \(z=x\), \(w=z\), and every
temporal seam is included. In particular it bounds the absolute
four-dimensional sum of the first two global mass derivatives.
There is no condition of the form \(bV_c<\text{constant}\).

## 2. Original cubic, exact differences and full Wick content

The [newly merged original E07 inventory](sources/wilson_defect_inventory.md)
proves the coincident cubic cancellation. The separate same-packet
[covariant difference proof](../cubic/covariant_cubic_difference.md)
establishes its exact finite-lattice version at arbitrary compact
links, retaining all 108 local field coordinates. At identity links
the resulting original source is exactly

\[
\begin{aligned}
B_{\rm cubic}(1;x)=\frac1\beta\sum_{\mu,a}
\gamma_\mu\lambda_x^a\lambda_x^TC\operatorname{ad}(T_a)
\Big[&(1+\gamma_\mu)(\lambda_{x-\mu}-\lambda_x)\\
&-(1-\gamma_\mu)(\lambda_{x+\mu}-\lambda_x)\Big].
\end{aligned}
\tag{6}
\]

No continuum expansion is used. Adding the two coincident terms
in the brackets of (6) produces the complete four-direction
coincident cubic, which is zero. Individual direction contributions
need not vanish. Every incoming and outgoing row remains.

Treat the full difference in each bracket as a marked endpoint row.
The exact complete coefficient price is still \(336/\beta\) per
output spinor and \(1344/\beta\) for all four outputs:

\[
3\cdot2\cdot2\cdot4
+3\cdot3\cdot2\cdot2\cdot8=336.
\tag{7}
\]

Here the full entry sum of \(C(1\pm\gamma_0)\) is four, and the
full entry sum of \(C(1\pm\gamma_j)\) is eight for each spatial
direction. Each adjoint generator has two nonzero unit entries.
The four gamma rows each have one unit-modulus entry. The complete
derivative-row polynomial has 273 canonical monomials per output,
with absolute coefficient sum 336; the exact verifier reconstructs
all of them. It does not price a difference by separately taking
absolute values of its two value rows.

Each monomial contains one field of each of the three colors. The
full identity Gaussian covariance is color diagonal. Hence all
nine six-field Wick pairings containing an internal contraction
vanish exactly. Of the remaining six all-crossing pairings, exactly
one matches the three colors. Its three full spinor covariance
entries keep their original fermionic permutation sign.

Each source in (6) has one marked row. In the surviving pairing,
the two marks either lie on two different crossing lines, or on
the same crossing line. The latter requires a genuine second
endpoint difference; replacing it by two first-difference bounds
on different lines would miss an original contribution.

## 3. Full temporal inverse and coefficient bounds

Use \(Y(u)\), \(w\), \(b\), \(\omega_f\), and \(\omega_b\)
from the [published full reference mass theorem](sources/reference_mass_jets.md).
At each original spatial momentum, \(Y\) is the complete temporal
Fourier inverse, including its coincident contact and both thermal
images. The actual first and second images remain antiperiodic.
At the existing coefficient radius \(1/(4N)\), that theorem gives

\[
\sum_{n\ge0}\frac{\|\partial_m^nY(u)\|}{n!(4N)^n}
\le4e^{-\omega_f\min(u,N-u)/2},
\tag{8}
\]

\[
\sum_{n\ge0}\frac{\|\partial_m^n\partial_0^cY(u)\|}{n!(4N)^n}
\le\left(4\sinh\omega_f+\frac{10}{N}\right)
e^{-\omega_f\min(u,N-u)/2}
\tag{9}
\]

at the separated times used here. In particular the \(10/N\)
in (9) includes the propagated temporal contacts. The complete
coefficient estimate from the
[reference residual proof](sources/reference_transverse_defect.md),
equation (27), is

\[
\sum_{n\ge0}\frac{|\partial_m^n(\cosh\omega_f-1)|}{n!(4N)^n}
\le2(|m|+1/N)^2+14w.
\tag{10}
\]

For \(N\ge12\), the full signed cap gives \(|m|+1/N\le1/8\).
On the complete centered spatial zone,

\[
w\le2|\boldsymbol k|,\qquad
w\le|\boldsymbol k|^2/2,
\qquad
\sinh\omega_f\le54(|m|+|\boldsymbol k|),
\qquad e^{\omega_f/2}<4.
\tag{11}
\]

The first two estimates follow termwise from
\(1-\cos k\le|k|\) and \(1-\cos k\le k^2/2\), followed by
\(\sum_j|k_j|\le\sqrt3|\boldsymbol k|<2|\boldsymbol k|\).
The last two are the published full-grid energy bounds.

At separated temporal sites the complete image matrix obeys

\[
Y(u+1)+Y(u-1)-2Y(u)=2(\cosh\omega_f-1)Y(u).
\tag{12}
\]

This is an exact matrix identity for the full mass series. It holds
in a neighborhood of every real center in the stated cap. At
\(t=N/3\), all sites in (12) and the shifted uses below are
separated from the contact.

For a single temporal difference,

\[
Y(t\pm1)-Y(t)=\pm\partial_0^cY(t)
+(\cosh\omega_f-1)Y(t).
\tag{13}
\]

Using (8)–(11), its complete coefficient norm is at most

\[
\left[216(|m|+|\boldsymbol k|)+\frac{10}{N}
+8(|m|+1/N)^2+56w\right]e^{-t\omega_f/2}
\le512(|m|+1/N+|\boldsymbol k|)e^{-t\omega_f/2}.
\tag{14}
\]

For two temporal differences, the exact value is either
\(-2(\cosh\omega_f-1)Y(t)\), when their shifts are opposite,
or \(2(\cosh\omega_f-1)Y(t\pm1)\), when their shifts agree.
Equations (8), (10), and (11) therefore bound its complete series by

\[
[64(|m|+1/N)^2+448w]e^{-t\omega_f/2}
\le512(|m|+1/N+|\boldsymbol k|)^2e^{-t\omega_f/2}.
\tag{15}
\]

A spatial endpoint difference multiplies the exact Fourier matrix
by \(e^{\pm ik_j}-1\), of modulus at most \(|k_j|\).
Thus (14) bounds every first endpoint difference, and (15) bounds
every pair of endpoint differences, including mixed spatial/time
and different spatial directions. Shifting the second covariance
endpoint reverses the Fourier shift, already covered by both signs.
No direction is omitted.

The spatial-zero mode is retained. At \(m=0\) its separated
zeroth-order inverse is \(\gamma_0/2\), so its undifferentiated
endpoint differences vanish. Its first two mass coefficients do
not all vanish. Equations (8)–(15) include them through their
\(1/N\) terms; no division by \(\sinh0\) occurs.

## 4. Every spatial mode and the exact separated constants

The polynomial kernel proof gives

\[
\omega_f\ge|\log(1+m)|,\qquad
\omega_f\ge|\boldsymbol k|/9.
\]

Consequently, at \(t=N/3\),

\[
e^{-t\omega_f/2}
\le e^{-N|\log(1+m)|/12}e^{-N|\boldsymbol k|/108}.
\tag{16}
\]

Write the original centered spatial grid as
\(\boldsymbol k=2\pi\boldsymbol n/N\). Enlarge its positive
majorant to every integer vector. A shell of maximum integer
coordinate magnitude \(r\ge1\) has exactly \(24r^2+2\) sites,
and \(r\le|\boldsymbol n|<2r\). Since \(3<\pi<4\),

\[
e^{-N|\boldsymbol k|/108}
\le(18/19)^r,
\qquad N|\boldsymbol k|<16r.
\tag{17}
\]

The first inequality uses \(e^{1/18}>19/18\). Repeated
application of \(x\,d/dx\) to \(x/(1-x)\), at \(x=18/19\),
gives the complete shell prices

| Power of \(N|\boldsymbol k|\) | Including all spatial momenta |
|---|---:|
| 0 | \(1+\sum_{r\ge1}(24r^2+2)(18/19)^r=303733\) |
| 1 | \(16\sum_{r\ge1}(24r^3+2r)(18/19)^r=269627328\) |
| 2 | \(256\sum_{r\ge1}(24r^4+2r^2)(18/19)^r=319154531328\) |

The initial 1 in the first row is the full spatial-zero mode.
Combining (8), (14)–(17), with \(|m|+1/N\le(1+M)/N\),
gives the following coefficient bounds for the complete original
position-space inverse at any spatial displacement:

| Number of marked endpoint differences | Complete mass-series upper bound |
|---|---|
| 0 | \(1214932\,N^{-3}e^{-N|\log(1+m)|/12}\) |
| 1 | \(138204703232\,(1+M)N^{-4}e^{-N|\log(1+m)|/12}\) |
| 2 | \(163683373935104\,(1+M)^2N^{-5}e^{-N|\log(1+m)|/12}\) |

The exact coefficients are

\[
4\cdot303733=1214932,
\]
\[
512(303733+269627328)=138204703232,
\]
\[
512(303733+2\cdot269627328+319154531328)
=163683373935104.
\tag{18}
\]

They bound the complete twelve-coordinate blocks. Multiplication by
the original unitary charge matrix does not change them.

## 5. Both placements of the two differences prove (2)

For two different marked crossing lines the product price is

\[
(138204703232)^2(1214932)
=23205857257746217090671443968.
\]

For both marks on one crossing line it is

\[
(163683373935104)(1214932)^2
=241606442403511786890960896.
\tag{19}
\]

The first is the larger. Every source-pair monomial has exactly
one of these placements, so their maximum, rather than an omission
of either placement, bounds the full sum. Each price multiplies
\((1+M)^2N^{-11}e^{-N|\log(1+m)|/4}\).

Multiply by the complete source coefficient price
\(1344^2/\beta^2\), retaining all source spinors, and sum over
all \(N^3\) spatial sink sites. The complete mass-series norm is
bounded by

\[
\frac{41917575375528270794695093411381248}{\beta^2}
(1+M)^2N^{-8}e^{-N|\log(1+m)|/4}.
\tag{20}
\]

Extracting its \(j\)-th coefficient costs exactly
\(j!(4N)^j\). This proves (2). The coefficient extraction keeps
every distribution of the mass marks among all three crossing
lines and all terms in each marked difference. No bound on the
third derivative of the complete retained integration operator
is used.

## 6. Exact normalized local mass responses

For this section use the original unexpanded point-split source,
so every source endpoint is at distance at most one from its
center. Its coefficient price is still \(1344/\beta\).

Temporarily give the original scalar mass an independent increment
at each fine site. This changes the same complete quadratic
action by
\(\sum_z\delta m(z)\lambda_z^TC\lambda_z/2\); no field is
removed. There is an explicit common domain for these local marks:

\[
\sup_z|\delta m(z)|\le\frac1{2N}.
\]

Indeed the exact squared singular value of the real centered free
Fourier matrix is

\[
\begin{aligned}
&\left[m+\sum_{\mu=0}^3(1-\cos k_\mu)\right]^2
 +\sum_{\mu=0}^3\sin^2k_\mu\\
&=m^2+2(1+m)\sum_{\mu=0}^3(1-\cos k_\mu)
 +2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)\\
&\ge4(1-1/2592)\sin^2(\pi/(2N))>N^{-2}.
\end{aligned}
\]

Thus the full inverse has operator norm less than \(N\), and the
complete local-mass resolvent series converges on the displayed
domain. This gives a nonzero finite Gaussian normalization without
a physical partition estimate. The covariance remains exactly
color diagonal. Therefore the complete six-field expectation still
equals the same three-crossing expression for every such increment.

Differentiating that finite normalized identity shows that all
vacuum-only mass contractions cancel exactly. One local increment
replaces one crossing inverse by

\[
-D_W^{-1}(x,z)D_W^{-1}(z,y).
\tag{21}
\]

Two local increments on one crossing inverse give both ordered
products

\[
D_W^{-1}(x,z)D_W^{-1}(z,w)D_W^{-1}(w,y)
+D_W^{-1}(x,w)D_W^{-1}(w,z)D_W^{-1}(z,y).
\tag{22}
\]

The remaining terms put the two increments on two different
crossing lines. There are three first-order placements, three
second-order placements with (22), and six ordered two-line
placements. The charge matrix remains on the final endpoint of
each actual covariance; its unitarity leaves the following norm
prices unchanged. Equations (4) and (5) are exactly these local
derivatives of the normalized Gaussian, including equal insertion
sites.

The [published complete positive convolution bounds](sources/spacetime_two_jet_sources.md),
equations (20)–(23), prove **before any cancellation of intermediate
sites** that

\[
\sum_z\|D_W^{-1}(x,z)\|\,\|D_W^{-1}(z,y)\|
\le\frac{2^{29}3^{12}}{(1+|x-y|_\infty)^2},
\tag{23}
\]

\[
2\sum_{z,w}\|D_W^{-1}(x,z)\|\,
\|D_W^{-1}(z,w)\|\,\|D_W^{-1}(w,y)\|
\le\frac{2^{49}3^{18}}{1+|x-y|_\infty}.
\tag{24}
\]

The undifferentiated complete inverse has the corresponding price
\(2^93^6/(1+|x-y|_\infty)^3\). These inequalities require no
positive mass; their unused exponential factors can be bounded
by one.

If the two source centers are at distance \(|x|_\infty\), each
crossing line has distance at least
\(\max(0,|x|_\infty-2)\). The exact inequality

\[
1+\max(0,|x|_\infty-2)\ge(1+|x|_\infty)/3
\tag{25}
\]

and all the placements above give the complete local-response
prices, after absolute sums over their mass-insertion sites,

\[
\frac{1344^2}{\beta^2}
\left\{
\frac{2^{27}3^{27}}{(1+|x|_\infty)^9},\quad
\frac{2^{47}3^{33}}{(1+|x|_\infty)^8},\quad
\frac{2^{67}3^{39}}{(1+|x|_\infty)^7}
\right\}.
\tag{26}
\]

For the second price the exact multiplicity is three. For the
third price it is

\[
3(2^{49}3^{18})(2^93^6)^2
+6(2^{29}3^{12})^2(2^93^6).
\]

This includes both terms of (22) through its coefficient in (24).
All twelve coordinates at each inserted local mass density remain.

A four-dimensional torus shell at integer radius \(r\ge1\) has
at most \(64r^3+16r\le80r^3\) sites. For each of the exponents
\(p=9,8,7\), the full spatial sum is therefore bounded by

\[
\sum_x(1+|x|_\infty)^{-p}
\le1+80\sum_{r\ge1}r^{3-p}
\le1+80\left(1+\frac1{p-4}\right).
\tag{27}
\]

The three values are \(97,101,323/3\). Inserting them into (26)
proves (3). This is an absolute local susceptibility estimate for
the complete original identity-source cubic and its first two
mass responses. It is stronger than differentiating an absolute
bound after all mass-insertion sites have been summed.

## 7. Bare coupling, previous terminal bounds and scope

For this fixed normalized identity Gaussian the original source
pair has exactly the bare-coupling factor \(\beta^{-2}\). Its
bare-beta derivative of order \(k\) equals
\((-1)^k(k+1)!\beta^{-k}\) times the same coefficient. Thus the
mixed first-two mass and bare-beta responses of this particular
source evaluation follow from (2)–(3) with that exact additional
factor. This statement does not replace the Wilson-action or
normalized coarse-kernel scores in the actual interacting beta
derivative.

The prior [complete connected source theorem](sources/physical_current_joint_domain.md)
controls the full unsaturated source logarithm at a fixed admissible
coarse center. The [physical terminal theorem](sources/complete_physical_saturation.md)
then has an extensive absolute source norm. Neither theorem is
superseded by (2) or (3). Here the particular normalized Gaussian
source correlation is evaluated exactly: vacuum contractions cancel,
and its three complete crossing lines are summable through two
local mass insertions. This is the precise local supplier absent
from a volume-times-rooted-norm estimate.

The full interacting original density still contains nonidentity
source coefficients, all higher generated fermion degrees and all
coarse fields. At arbitrary links the original adjoint transports
do not preserve the identity color cancellation. A general odd
source cut can still have one crossing line. The estimates here
therefore do not bound the full physical defect Gram bracket after
the two independent coarse integrations, nor do they establish
endpoint signs or the physical trajectory derivative.

No Yang–Mills mass gap or physical exponential-clustering premise
is introduced. The mass-dependent exponential written in (2) is
only the exact free Wilson dispersion price, and equals one at
zero mass. All summability in (3) is polynomial. The common
physical partition still cancels from the Ward ratio; no new
physical-partition lower-bound prerequisite is introduced.
The fixed bare trajectory remains \(g_N^2=K_0/\log N\).
Original B08 is open; accepted Wilson score: 40.

## 8. Exact verification

Run `python3 -I -B verify_local_cubic_difference_response.py --check`.
The verifier pins the imported source bytes, reconstructs the full
108-coordinate derivative-row polynomial and its 273/336 prices,
checks all fifteen six-field Wick pairings, the full temporal
difference identities and their first two mass coefficients,
the spatial-zero/contact negative controls, all shell constants,
and the exact normalized local mass responses with complete local
twelve-coordinate insertions. Finite checks support the written
all-period proof and do not certify the missing interacting bound.
A distinct internal AI review is required.
