# A complete hierarchical-source bound at nonnegative Wilson bare mass

**24 November 2026. New normalized theorem, with a decoupling consequence.**

This note proves a source bound for the **actual** iterated forest average,
including every spinor, color, source degree and near-kernel contribution.
The gauge law is the complete normalized compact Wilson–Majorana law.
The proof uses local conditional densities; it incurs no factor exponential
in the total lattice volume. It applies at nonnegative bare mass. On the
physical sequence `g_N^2 = K/log N`, it implies that these physically
normalized fermion source coefficients vanish. It therefore does **not**
construct the desired interacting massless trajectory or resolve the
negative-bare-mass part of C14.

Use the original conventions `D_W(m)`, `C`, `S_W`, `lambda`, and `F` from
[`full_block_source_probe.md`](../../stage35_20261124/sources/full_block_source_probe.md).
The canonical dimensionless Wilson matrix has

\[
 \operatorname{Re}D_W(m)
 =m+\frac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1).
 \tag{1}
\]

All periods below are multiples of a fixed integer `L >= 2`. One may take
`L` to be a fixed power of three, so this is a cofinal subsequence of the
actual repeated scale-three lattices. Gauge time is periodic and fermion
time is antiperiodic. Work throughout with

\[
 0\le m\le\frac1{2592},\qquad g>0.
 \tag{2}
\]

The upper bound in (2) is retained for compatibility with the previous
packet; the estimates below themselves hold at every nonnegative bare mass.
The positive Pfaffian orientation and strict thermal normalization are those
proved in [`positive_mass_contact.md`, section 1](../../stage35_20261124/currents/positive_mass_contact.md).
Write the full probability as

\[
 d\mu_m(U)=Z_m^{-1}e^{-S_W(U)/g^2}
       \frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}(C)}\,dU.
 \tag{3}
\]

## 1. A single-link conditional density with no exterior-volume factor

Hold every link except one fixed. For positive bare mass the remaining
Pfaffian is a strictly positive real polynomial in that link's four real
unit-quaternion coordinates. Its degree is at most `24`.

To verify this degree, the varied link changes only matrix entries touching
its two endpoint sites. There are `24` endpoint spinor-color rows. A term
in the Pfaffian can therefore use at most `12` varied entries. Each adjoint
link entry is quadratic in the fundamental quaternion coordinates. This
gives degree at most `24`, with the other entries and all exterior links
retained. At zero bare mass the same polynomial is nonnegative by continuity.

The following explicit constant bounds the conditional probability density
with respect to normalized Haar measure:

\[
 \boxed{
 M(g)=\frac{e\pi^2 4^{27}49^6}{32}
             \left(1+\frac{48\sqrt3}{g^2}\right)^3.}
 \tag{4}
\]

Here `e` is the base of the exponential function. The bound is independent
of the exterior links, lattice volume, lattice spacing, and bare mass in (2).

### Proof of the conditional bound

Choose any link value `U_0`. Left translation identifies a neighborhood of it
with the stereographic quaternion chart

\[
 U(z)=U_0\left[
   \frac{1-|z|^2}{1+|z|^2}\mathbf1
   +\frac{2i\,z\cdot\sigma}{1+|z|^2}\right],
 \qquad
 dU=\frac4{\pi^2}(1+|z|^2)^{-3}\,d^3z.
 \tag{5}
\]

Let `p(U)` denote the nonnegative Pfaffian polynomial with the exterior fixed.
Then `(1+|z|^2)^24 p(U(z))` is a nonnegative polynomial of degree at most `48`
in each coordinate. On the cube `[-r,r]^3`, tensor products of the first
`49` Legendre polynomials reproduce its value at the center. The one-variable
reproducing kernel is

\[
 \sum_{j=0}^{48}\frac{2j+1}{2r}P_j(0)P_j(z/r).
 \tag{6}
\]

For `|z| <= r`, the elementary inequality `|P_j(z/r)| <= 1` bounds its
absolute value by `49^2/(2r)`. Consequently positivity of the polynomial gives

\[
 \int_{[-r,r]^3}(1+|z|^2)^{24}p(U(z))\,d^3z
       \ge\frac{8r^3}{49^6}p(U_0).
 \tag{7}
\]

For completeness, `|P_j(x)| <= 1` follows from the integral formula
`P_j(cos theta) = pi^{-1} integral_0^pi (cos theta + i sin theta cos phi)^j dphi`:
the integrand has absolute value at most one. Thus (7) uses a finite
polynomial identity, not an unverified weighted-polynomial theorem.

One link belongs to six plaquettes. With the actual action
`S_W=2 sum_p(2-tr_2 U_p)`, varying that link changes the action by at most
`24 ||U-U_0||`. Equation (5) gives `||U(z)-U_0|| <= 2|z|`. Set

\[
 r=\left(1+\frac{48\sqrt3}{g^2}\right)^{-1}.
 \tag{8}
\]

On the cube in (7), `|S_W(U(z))-S_W(U_0)|/g^2 <= 1`. Since `r <= 1`, the
Haar factor in (5), together with the polynomial denominator, is bounded
below by `4/(pi^2 4^27)`. Integration over this cube alone therefore yields

\[
 \int p(U)e^{-S_W(U)/g^2}\,dU
 \ge e^{-1}\frac{32r^3}{\pi^2 4^{27}49^6}
                      p(U_0)e^{-S_W(U_0)/g^2}.
 \tag{9}
\]

This proves (4) for positive mass. At zero mass, use continuity of every
finite polynomial and `Z_0>0`; truncated nonnegative tests and monotone
convergence give the same conditional-density assertion almost everywhere.
An exterior for which the conditional normalizer vanishes has zero marginal
probability and causes no division in the integrated statement.

An upper conditional density bound given all other variables remains true
after conditioning on fewer variables: the latter conditional density is a
mixture of the former. The probability density on any specified set of `s`
links, conditional on its exterior, is consequently bounded by

\[
 \boxed{M(g)^s}
 \tag{10}
\]

relative to their product Haar measure. This is the local relative
normalization step. It is not a comparison of two extensive partition bounds.

## 2. A finite-cube covariant Laplacian has arbitrarily many inverse moments

Consider an `L^4` vertex cube and keep every internal positive edge. Its
numbers of vertices and edges are `L^4` and `4(L-1)L^3`. Define its positive
free-boundary covariant form on the full three-dimensional real adjoint
color field by

\[
 \frac12\sum_{(x,y)\ {\rm internal}}
              |\phi_x-\operatorname{Ad}U_{xy}\phi_y|^2.
 \tag{11}
\]

Call the lowest eigenvalue of this form `lambda_L`. This is an auxiliary
form inequality; no term of the physical action or source polynomial is
removed. All four original spinors carry copies of the same scalar form.

The independent-chord count after fixing an internal spanning tree is
`4(L-1)L^3-L^4+1`. Define its excess over one as

\[
 p_L=L^3(3L-4).
 \tag{12}
\]

Under product Haar on the internal links,

\[
 \boxed{
 \Pr_{\rm Haar}(\lambda_L\le\epsilon)
       \le \min\{1,(1024L^6\epsilon)^{p_L}\}.}
 \tag{13}
\]

Therefore, for each real `0 < k < p_L`,

\[
 \boxed{
 \int \lambda_L^{-k}\,dU_{\rm internal}
       \le\frac{p_L}{p_L-k}(1024L^6)^k.}
 \tag{14}
\]

### Proof, including the color-direction entropy

Choose a coordinate-ordered internal spanning tree rooted at a corner. Its
root-to-vertex paths contain at most `4(L-1)` edges. Product Haar permits
fixing its links to the identity; all remaining `p_L+1` chord links remain
independent Haar variables. This change is used only to compute the Haar
probability of (11).

If `lambda_L <= epsilon`, choose a real normalized eigenvector. The sum of
its squared edge errors is at most `2 epsilon`, and its largest site norm
is at least `L^{-2}`. Transport along a tree path gives

\[
 |\phi_x-\phi_{\rm root}|\le\sqrt{8(L-1)\epsilon}.
 \tag{15}
\]

For `epsilon <= (1024 L^6)^{-1}`, this implies
`|phi_root| >= 1/(2L^2)`. On every chord the same root vector then obeys

\[
 \left|(1-\operatorname{Ad}U)\frac{\phi_{\rm root}}
                                      {|\phi_{\rm root}|}\right|
 \le 2\sqrt2 L^2(4\sqrt{L-1}+1)\sqrt\epsilon
 \le16L^3\sqrt\epsilon.
 \tag{16}
\]

Put `delta=16L^3 sqrt(epsilon)`, so `delta <= 1/2`. A maximal
`delta`-separated family on the unit two-sphere has at most `16/delta^2`
points: its chord-radius `delta/2` caps are disjoint and have area
`pi delta^2/4`. It is a `delta` net. Replacing the direction in (16) by
one of its net points makes the allowed movement at most `3 delta`.

For a fixed unit direction, an independent Haar adjoint rotation sends it
uniformly to the unit two-sphere. The probability of movement at most
`3 delta` is exactly `9 delta^2/4`. Independence of all chords and the net
union bound give

\[
 \Pr_{\rm Haar}(\lambda_L\le\epsilon)
 \le\frac{16}{\delta^2}
                  \left(\frac{9\delta^2}{4}\right)^{p_L+1}.
 \tag{17}
\]

At `epsilon=(1024L^6)^{-1}`, the right side is
`64(9/16)^{p_L+1} <= 1`. Indeed `p_L+1 >= 17` for `L >= 2`, and already
`64*9^8 < 16^8`. Rescaling the exact power `epsilon^{p_L}` in (17) proves
(13). Integrating its inverse-power tail proves (14): the part above the
threshold contributes `(1024L^6)^k`, and the remaining integral contributes
`k(1024L^6)^k/(p_L-k)`.

For the particularly convenient `3^4` cube,

\[
 p_3=135,\qquad 4(3-1)3^3=216,\qquad1024\,3^6=746496.
 \tag{18}
\]

Combining the **full-law** conditional bound (10) with (14), for every cube
in any volume,

\[
 \boxed{
 \mathbb E_{\mu_m}[\lambda_L^{-k}]
 \le M(g)^{4(L-1)L^3}
       \frac{p_L}{p_L-k}(1024L^6)^k.}
 \tag{19}
\]

No independence of the cubes under the physical measure is asserted or used.
The exponent in (19) counts the fixed cube's internal edges, not the total
number of lattice edges.

## 3. Full Wilson inverse between arbitrary gauge-dependent rows

Let `K` denote the positive covariant lattice form on the right side of (1)
at `m=0`; it acts on all spinor-color fields. This paragraph introduces the
letter only for this existing full form. Where it is positive definite,

\[
 \operatorname{Re}(K^{-1/2}D_W(m)K^{-1/2})\ge1,
 \qquad
 \|K^{1/2}D_W(m)^{-1}K^{1/2}\|\le1.
 \tag{20}
\]

The second assertion follows because an operator with real part at least one
has inverse norm at most one. For **every** full row matrix `F(U)`, including
arbitrary spacetime gauge dependence,

\[
 \|F D_W(m)^{-1}F^\dagger\|
       \le\|F K^{-1}F^\dagger\|.
 \tag{21}
\]

This is a bound on the full matrix norm, not just its real part.

Partition the lattice into disjoint `L^4` vertex cubes. Their internal-edge
forms sum to a form no larger than `K`, since all inter-cube edge squares
are nonnegative. The thermal seam lies on the cube boundaries; its complete
antiperiodic edge squares remain in `K`. Inverting this positive form
inequality gives

\[
 \|F D_W(m)^{-1}F^\dagger\|
 \le\sum_{\rm cubes}\frac{\|F|_{\rm cube}\|^2}{\lambda_L({\rm cube})}.
 \tag{22}
\]

The restricted row in (22) means the columns supported on that cube; the
original `F` retains every column and is the sum of all these pieces. No
physical field or source coefficient is changed.

Suppose deterministic numbers `b_cube >= 0` obey
`||F|_cube(U)||^2 <= b_cube` for all compact fields, and write
`B_F = sum_cube b_cube`. For every integer `1 <= k < p_L`, convexity gives

\[
 \left(\sum_{\rm cubes}\frac{b_{\rm cube}}{\lambda_L}\right)^k
 \le B_F^{k-1}\sum_{\rm cubes}b_{\rm cube}\lambda_L^{-k}.
 \tag{23}
\]

Together with (19), this proves

\[
 \boxed{
 \mathbb E_{\mu_m}\|F D_W(m)^{-1}F^\dagger\|^k
 \le B_F^k M(g)^{4(L-1)L^3}
               \frac{p_L}{p_L-k}(1024L^6)^k.}
 \tag{24}
\]

The moment bound is independent of the number of source-containing cubes and
of the exterior volume. Increasing the fixed `L` permits any specified finite
moment order. Since (13) proves positivity of every cube form almost surely
under Haar, the temporary invertibility used in (20) holds almost surely.
The source-polynomial argument below also gives a direct mass-continuity
extension through exact kernels, without using an inverse there.

## 4. The actual hierarchical row has the required budget

For a physical cube of side `R`, fine spacing `a`, and `b=R/a=3^j`, the
actual full twelve-output hierarchical row is

\[
 F_b=R^{-3/2}b^{-1/2}Q_b.
 \tag{25}
\]

At every fine site its coefficient is `a^{5/2}R^{-4}` times the actual
hierarchical adjoint transport, with all four spinors. Every transport is
orthogonal on color. If an auxiliary `L^4` cube contains `n_cube` fine sites
of this source cube, direct multiplication of the row by its adjoint gives

\[
 (F_b|_{\rm cube})(F_b|_{\rm cube})^\dagger
       =a^5R^{-8}n_{\rm cube}\,\mathbf1_{12}.
 \tag{26}
\]

Therefore its budget in (24) is exactly

\[
 \boxed{B_{F_b}=a^5R^{-8}b^4=\frac{a}{R^4}
                        =\frac1{bR^3}.}
 \tag{27}
\]

This calculation is insensitive to the times at which the hierarchical paths
branch. It does not compare them to a direct forest, factor out a common
temporal transport, or use a time-local positive source majorant.

For finitely many physical source cubes with sides `R_j`, stack all their
full twelve-output rows. The norm squared of the stacked rows on one auxiliary
cube is at most the sum of the squared norms of its constituent row maps.
Thus, including overlaps between source cubes,

\[
 B_F\le a\sum_j R_j^{-4}.
 \tag{28}
\]

A bounded gauge-dependent matrix on the finite source output multiplies this
budget by its squared norm. If charge/chirality completion of the requested
rows is needed, retain the four rows specified in the preceding source packet;
the budget grows by at most four. Ordinary fixed physical profiles have the
same `a` factor times their squared physical four-dimensional row norm.

## 5. Every Majorana source coefficient, including saturation

Take the complete compatible source list of the preceding source packet,
with `r` outputs. Its ordered source polynomial is `P_m(U)` and its empty
coefficient is the full oriented Pfaffian. For a subset `I` of `2k` source
outputs, the invertible-matrix Gaussian identity expresses the coefficient as
the empty Pfaffian times a `2k`-row Pfaffian of the full source covariance.
The source charge matrix is unitary, so the covariance norm equals
`||F D_W^{-1}F^dagger||`. The determinant identity for a skew matrix therefore
bounds the absolute coefficient by

\[
 |P_{m,I}(U)|\le
   \frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}(C)}
                   \|F D_W(m)^{-1}F^\dagger\|^k.
 \tag{29}
\]

Consequently, for every bounded measurable spacetime gauge spectator `O`,

\[
 \boxed{
 \frac1{Z_m}\int e^{-S_W/g^2}|O(U)P_{m,I}(U)|\,dU
 \le\|O\|_\infty B_F^k M(g)^{4(L-1)L^3}
             \frac{p_L}{p_L-k}(1024L^6)^k,\quad k<p_L.}
 \tag{30}
\]

All odd coefficients vanish by the original fermion parity. Summing (30)
over **every** even subset gives the complete weighted exterior coefficient
norm for any fixed finite list of source tags. Choose `L=3^q` so that
`p_L > floor(r/2)`; no finite source degree then remains unbounded.

For example, for one complete twelve-output physical cube the exact exterior
Hilbert norm from the preceding packet obeys

\[
 \|P_m(U)\|_t
 \le \frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}(C)}
               (1+t^2\|F_bD_W(m)^{-1}F_b^\dagger\|^2)^3.
 \tag{31}
\]

Using `L=3` and integrating all four terms gives the explicit bound

\[
 \boxed{
 \frac1{Z_m}\int e^{-S_W/g^2}\|P_m(U)\|_t\,dU
 \le1+M(g)^{216}
       \sum_{j=1}^{3}\binom3j t^{2j}
          \left(\frac{746496}{bR^3}\right)^{2j}
                      \frac{135}{135-2j}.}
 \tag{32}
\]

Equation (32) includes all `2^12` source subsets, with zero odd coefficients.
It is valid for the **actual hierarchical** source, under the complete
physical gauge law, at every blocking depth compatible with the tiling.

The proof can be carried out first for `m>0`, where the original Dirac matrix
is invertible everywhere. Every source coefficient before division is a
complementary-Pfaffian-minor polynomial. At any fixed cutoff these polynomials,
their exterior norm, and their compact gauge integrals are continuous as
`m` decreases to zero. Since `Z_0>0` and every constant in (30)--(32) is
independent of `m`, continuity proves the same bounds at `m=0`, including
all exact kernel-saturated coefficients. The inverse is never used to define
those coefficients on a kernel stratum.

The absolute bound also controls the gauge-L1 norm after disintegration by
any retained gauge map. It does **not** assert a supremum of normalized
conditional source ratios at each prescribed retained gauge field.

## 6. What the bound actually says on physical refinement

Take a fixed physical period `ell`, `a=ell/N`, fixed positive physical source
sides `R_j`, and the original weak-coupling sequence

\[
 g_N^2=\frac{K}{\log N},\qquad K>0,
 \qquad 0\le m_N\le\frac1{2592}.
 \tag{33}
\]

Let `A_F=ell sum_j R_j^{-4}`, so (28) gives `B_F <= A_F/N`. Define
`E_L=4(L-1)L^3`, `P_L=3E_L`, and `c_K=48 sqrt(3)/K` only for displaying
the explicit finite constants in the next estimate. For each integer
`1 <= k < p_L`, (24) is bounded by

\[
 \frac{p_L}{p_L-k}(1024L^6 A_F)^k
 \left(\frac{e\pi^2 4^{27}49^6}{32}\right)^{E_L}
 N^{-k}(1+c_K\log N)^{P_L}.
 \tag{34}
\]

There is a completely explicit power bound. For each integer `s>=1`,
maximizing `x^s exp(-kx/2)` over `x>=0` gives `(2s/(ek))^s`. For `s=0`
the maximum is one. Expanding the finite binomial in (34) therefore gives

\[
 \begin{aligned}
 N^{-k}(1+c_K\log N)^{P_L}
 &\le N^{-k/2}
 \left[1+\sum_{s=1}^{P_L}\binom{P_L}s
           c_K^s\left(\frac{2s}{e k}\right)^s\right].
 \end{aligned}
 \tag{35}
\]

Equations (30), (34), and (35) prove that **every positive fermion source
degree tends to zero in absolute gauge-L1 norm**, uniformly over bounded
spacetime gauge spectators. They also give an explicit cutoff-uniform bound
and an explicit vanishing rate. A fixed power of `log N` multiplying any
source row is absorbed by another finite binomial/power estimate and does
not prevent this conclusion.

This conclusion is a vanishing statement for the declared bounded-row source
algebra on the bare-nonnegative sequence. It does not establish decoupling of
the entire physical fermion sector or determine its spectrum. Fine-curvature
rows carry inverse powers of the spacing, and Wilson-line composites may
require their own cutoff-dependent renormalization; those extensions are not
proved here. It is not a massless supersymmetry theorem. In particular, a
construction with a nonzero limiting coefficient in this fixed physical
source algebra cannot use a bare mass that remains nonnegative along an
infinite refinement subsequence while retaining this normalization.

## 7. Scope review requested

The proved results supply:

- the complete normalized original gauge law, with a **local** conditional
  density estimate independent of exterior volume;
- all actual hierarchical source paths and all spinor-color outputs;
- every degree of any fixed finite source list, by an explicitly chosen
  fixed auxiliary cube size;
- near-zero integrability and continuity through every exact kernel;
- arbitrary bounded spacetime gauge spectators and gauge-L1 disintegration;
- a vanishing theorem at fixed physical resolution on the nonnegative
  bare-mass sequence (33).

The following are not established:

- an absolute source or sign-ratio bound at negative bare mass;
- compatibility with the interacting tuned Wilson mass trajectory;
- a supremum over all normalized conditional coarse gauge fields;
- renormalization of fine-curvature or other rows whose norm carries extra
  inverse powers of the fine spacing;
- a nonzero physical fermion limit or supersymmetric interacting continuum.

At negative mass, two indispensable steps fail: the single-link Pfaffian
need not be a nonnegative polynomial, and (20) need not hold with real part
at least one. Merely replacing the physical weight by its absolute value
would leave the unproved ratio of its partition function to `Z_m`.
The companion [negative-mass density lemma](negative_mass_density_boundary.md)
shows that the same local polynomial-density bound does extend to the
absolute-Pfaffian ensemble. Its normalization ratio and the failed sectorial
inverse comparison remain distinct unproved steps.
No completion credit is requested without a separate review against the
unchanged C14 statement and its intended physical mass domain.
