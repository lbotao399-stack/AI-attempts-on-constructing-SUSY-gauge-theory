# Quantitative certificates for the complete finite-volume Ward mass

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, delegated agent
milestone_route_audit. Date: 24 November 2026 (America/Los_Angeles).
Bounded continuation of B08,
Issues 15 and 78; their existing owners and branches are unchanged.
Canonical input: dc83e119eb1fd5ed4f85ca69f6e56087546cc824.
Subsequent canonical coordination pin observed:
042c354437f8d4571f4065fe6f34ebaf6e3433bc.

**Result.** A finite rational certificate proves a simple zero of the actual
six-amplitude Ward quotient on an entire mass interval, with a prescribed
positive mass-derivative lower bound and an explicit positive interval in
the gauge coupling. The certificate uses the full compact Haar integral and
complete complementary Majorana Pfaffians. An exact implementation and a
twelve-Majorana SU(2) algebraic control are supplied.

**Execution boundary.** The replay does not compile or execute the six source
polynomials of a four-dimensional Wilson lattice. Accordingly no particular
physical period or coupling is certified here. The application theorem is
conditional on the correctly compiled complete six integrands. A separate
termination argument uses the strict fixed-period limits proved in PR81; it
does not supply a cutoff-uniform running-coupling interval or B08 closure.

## 1. Inherited mass condition and its complete polynomial input

Use exactly PR75 at 9ce2bb410e7e9a41022872c9344317e1a4b7bab2 and PR81
at 43e9be571916c970549ea327bff3f362dd98b2b1. The original thermal Wilson
theory has all \(12V\) Majorana coordinates, \(V=N^4\), all \(4V\) SU(2)
links, the original clover currents and temporal seam. Take \(3\mid N\)
and \(t=N/3\) in the stated separated-current domain. The hats below mean
the unnormalized physical amplitudes of those sources:

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
               \widehat c_2\widehat\tau_1,\qquad
\mathfrak m=P/\widehat\delta .
\tag{1}
\]

These are products of complete integrated amplitudes, not integrals of their
pointwise products. The physical partition factors cancel exactly in (1).
Its positivity on \(|m|\le1/2592\) remains the imported thermal theorem.

Before gauge integration each of the six amplitudes is a finite polynomial
in \(m\) and the real quaternion coordinates of every original link.
This follows by performing the complete finite Berezin integral, with the
two original source insertions, as complementary Pfaffian polynomials.
Each mass degree is at most \(6V-1\). No inverse on a singular physical
background is required. All source contacts and saturation remain in the
underlying generating polynomial.

The actual source compiler is part of the input obligation. In particular
the executable engine accepts exact **real rational scalar-channel**
polynomials. A representation in \(\mathbb Q(i)\) must retain both parts and
justify the reality of the chosen full scalar amplitude by the original
convention or its exact symmetry before its real part is supplied. For a
proved real amplitude, linearity gives
\(\int J=\int\operatorname{Re}J\); this is an equality of that scalar
functional. Imaginary terms are not silently deleted. Real algebraic
constants would require separately certified coefficient enclosures; this
version implements rational inputs only.

The full cubic term of the supersymmetry defect is not changed by using
(1). The exact identity
\(s_i+b_i+mc_i=0\) from PR75 continues to relate this quotient to that
complete defect and to its four- and six-gluino mass response.

## 2. Exact all-link Haar integration and its coefficient error

Use the existing coupling \(\beta=4/g^2\). The scalar exponent is
\(-\beta S_W/4\). Since each of the \(6V\) plaquettes contributes
\(1-\operatorname{Tr}U_p/2\) between zero and two,

\[
0\le S_W/4\le12V.
\tag{2}
\]

Fix a positive rational center \(\beta_0\). Multiply every unnormalized
amplitude by the **same fixed scalar** \(e^{12V\beta_0}\). The multiplier
is independent of \(m\), the source channel, and the varying coupling.
At the center the resulting gauge weight is
\(e^{\beta_0(12V-S_W/4)}\).

For an integer \(L\) satisfying \(L+2>12V\beta_0\), replace that exponential
only in the numerical certificate by its degree-\(L\) Taylor polynomial.
The actual regulator is unchanged. For \(0\le x\le12V\beta_0\),

\[
0\le e^x-\sum_{k=0}^{L}\frac{x^k}{k!}
\le
\frac{(12V\beta_0)^{L+1}}{(L+1)!}
\frac1{1-12V\beta_0/(L+2)}.
\tag{3}
\]

The ratio of each successive omitted term to its predecessor is at most
\(12V\beta_0/(L+2)<1\), which proves (3) by a geometric sum.

The polynomial integrals are exact. On a single complete SU(2) Haar factor,
with its four real quaternion coordinates,

\[
\int u_0^{2a_0}u_1^{2a_1}u_2^{2a_2}u_3^{2a_3}\,dU
=
\frac{\displaystyle\prod_{\nu=0}^3
             (2a_\nu)!/(4^{a_\nu}a_\nu!)}
     {(1+a_0+a_1+a_2+a_3)!}.
\tag{4}
\]

Any odd coordinate power gives zero. Equation (4) follows from the
normalized spherical measure on \(S^3\), or four independent Gaussian
moments divided by the radial moment. For all links, multiply their
individual values (4). Every original link is included.

For each scalar integrand, take the absolute sum of the rational
coefficients in its mass-degree-\(j\) quaternion polynomial. Denote this
explicit finite sum by \(M_{\Phi,j}\). Since every quaternion coordinate has
modulus at most one, it bounds that coefficient uniformly on the entire
compact domain. Let the right side of (3) be \(R_L\). The mass-coefficient
integration error obeys

\[
\left|[m^j]\left(
 e^{12V\beta_0}\widehat\Phi(\beta_0,m)
 -\widehat\Phi_L(m)\right)\right|
\le M_{\Phi,j}R_L.
\tag{5}
\]

All quantities on the right are rational and directly computable. The
corresponding complete mass-derivative error on \(|m|\le\varepsilon\) is

\[
\sup_{|m|\le\varepsilon}
\left|\partial_m^k\left(
 e^{12V\beta_0}\widehat\Phi(\beta_0,m)
 -\widehat\Phi_L(m)\right)\right|
\le
R_L\sum_{j\ge k}\frac{j!}{(j-k)!}
       \varepsilon^{j-k}M_{\Phi,j}.
\tag{6}
\]

Thus the response certificate controls all included mass derivatives,
including the exact complementary-minor derivatives, without numerical
differentiation.

## 3. Full-interval determinant and quotient-derivative tests

Form interval polynomials \(P,\widehat\delta\) from the six coefficient
enclosures (5), with ordinary outward rational interval arithmetic.
Choose a rational mass interval \([m_-,m_+]\subset[-1/2592,1/2592]\).
For the prescribed derivative lower bound \(\kappa>0\), form the full
polynomial

\[
P'\widehat\delta-P\widehat\delta'
                       -\kappa\widehat\delta^{\,2}.
\tag{7}
\]

Primes here are exact derivatives in the original bare mass. The implementation
uses \(\kappa=1/2\) in its executed control.

For each mass subinterval, substitute
\(m=m_-+(m_+-m_-)u\), \(0\le u\le1\). If the resulting polynomial is
\(\sum_{j=0}^n a_j u^j\), its coefficients in the Bernstein basis are

\[
b_k=\sum_{j=0}^{k}
       \frac{\binom{k}{j}}{\binom{n}{j}}a_j,\qquad
\sum_{j=0}^{n}a_j u^j
=\sum_{k=0}^{n}b_k\binom nk u^k(1-u)^{n-k}.
\tag{8}
\]

The weights on the right are nonnegative and sum to one. Positive lower
endpoints of **every** interval coefficient \(b_k\) therefore prove positivity
on the whole subinterval. Dyadic subdivision retains exact rational arithmetic.

The finite certificate requires:

1. One fixed sign of \(\widehat\delta\), with every sign-adjusted Bernstein
   coefficient strictly positive on every mass subinterval.
2. Every Bernstein coefficient of (7) strictly positive on every subinterval.
3. Endpoint signs \(P(m_-)/\widehat\delta(m_-)<0\) and
   \(P(m_+)/\widehat\delta(m_+)>0\).

These conditions imply a unique root \(m_*\) in the interior, together with

\[
\mathfrak m'(m)=
 \frac{P'\widehat\delta-P\widehat\delta'}{\widehat\delta^2}
 \ge\kappa,\qquad
|m-m_*|\le|\mathfrak m(m)|/\kappa .
\tag{9}
\]

Both the determinant and the full derivative are checked throughout the
interval. Endpoint signs alone are insufficient. The replay explicitly
rejects a quotient with correct endpoint signs but negative derivative in
the interior, and rejects a denominator that vanishes inside the interval.

## 4. A noncircular coupling continuation bound

For every varying \(\beta'>0\), the continued amplitudes are

\[
e^{12V\beta_0}\widehat\Phi(\beta',m).
\tag{10}
\]

The multiplier in (10) is fixed at \(\beta_0\). It is **not**
\(e^{12V\beta'}\). All six amplitudes have the same multiplier, so the
quotient and its mass derivative remain exactly unchanged.

Bound \(e^{12V\beta_0}\) by the rational number

\[
E_0=
 \sum_{k=0}^{L}\frac{(12V\beta_0)^k}{k!}+R_L.
\tag{11}
\]

Using (2), positivity of \(\beta'\), and normalized Haar mass one,

\[
\begin{aligned}
\left|\partial_{\beta'}[m^j]
      \left(e^{12V\beta_0}\widehat\Phi(\beta',m)\right)\right|
&\le
 e^{12V\beta_0}
 \int (S_W/4)e^{-\beta'S_W/4}
           |[m^j]J_\Phi(U,m)|\,dU\\
&\le12VE_0M_{\Phi,j}.
\end{aligned}
\tag{12}
\]

Consequently the coefficient drift from the true value at the center is
at most \(12VE_0|\beta'-\beta_0|M_{\Phi,j}\).

For completeness, the executable continuation calculation is explicit.
Its primitive base box is (5). Its enlarged box adds
\([-M_{\Phi,j},M_{\Phi,j}]\) to that base box, once and before choosing the
coupling interval. Every derived endpoint or Bernstein coefficient is
computed together with a Lipschitz bound on this fixed enlarged box.
For sums, add bounds. For a product, use

\[
L_{AB}\le
 \left(\sup_{\rm enlarged}|A|\right)L_B+
 \left(\sup_{\rm enlarged}|B|\right)L_A.
\tag{13}
\]

Let \(h>0\) be the lower margin of any one required sign condition, and let
its computed Lipschitz bound be \(L_h\). An allowed common primitive drift
is the minimum of one and every positive number \(h/(2L_h)\), omitting
zero Lipschitz bounds. Then every required sign margin remains at least
half its certified value.

Divide this common drift by \(12VE_0\), also impose radius at most
\(\beta_0/2\), and take any positive rational radius below the result.
If an inherited domain requires \(\beta'\ge\beta_{\min}\), also impose
radius at most \((\beta_0-\beta_{\min})/2\).
Every resulting \(\beta'\) satisfies the same entire-interval certificate.
The unique root varies real analytically there, by (9) and finite compact
analyticity.

There is no coupling-dependent enlarged envelope in this argument.
The boxes, \(E_0\), and all bounds in (13) are fixed at the center before
the radius is chosen.

## 5. Constructive use of the ordered compact theorem

At a fixed period suppose the complete leading functions in PR81 satisfy,
on a rational interval \([m_-,m_+]\), a strictly nonzero determinant,
strict opposite endpoint signs, and mass slope strictly greater than
the chosen \(\kappa\). These are hypotheses on that fixed-period limit,
not on a free pole substituted for the interacting quotient.

PR81 proves convergence with the required mass derivative. It follows
that the exact full compact integral has the three strict properties for
all sufficiently small positive \(g\) at this fixed period. For each such
fixed \(g\), (3) tends to zero as \(L\) increases.

A strictly positive polynomial on a compact interval eventually has
positive Bernstein coefficients after sufficiently fine dyadic subdivision.
Indeed on a cell of width \(h\), its degree-\(n\) Bernstein coefficients
differ from its value at the left endpoint by at most

\[
\sum_{j=1}^{n}\frac{h^j}{j!}
                   \sup|\partial_m^j\text{(polynomial)}|.
\tag{14}
\]

This tends to zero while the actual positive minimum stays positive.
Once that finite subdivision is fixed, sufficiently small coefficient
enclosures preserve all its margins.

A fair enumeration of rational coupling centers tending to \(g=0\),
Taylor orders, and mass subdivisions therefore eventually finds a finite
certificate. A finite enumeration stage must test all parameter tuples
in its finite range, rather than wait forever for a failed single center.
This is a terminating constructive search **conditional on the strict
fixed-period leading conditions and correct full input polynomials**.
Those conditions can be tested from PR81's finite formula with all harmonic
curvature terms retained. No four-dimensional source compiler or such
physical-period search has been executed in this packet.

The conclusion supplies a computable positive coupling point and a
sign-preserving neighborhood. It does not claim a certified entire interval
extending to \(g=0\), a practical complexity bound, or uniformity in \(N\).

## 6. Positive composition with the new actual Wilson signed domain

The concurrent independently reviewed source theorem is
[signed_reference_kernel_normalization.md](sources/signed_reference_kernel_normalization.md), frozen Git blob
51d819307e97743252ba08b46ed212fafa3d45fe. Its complete source and review
paths are recorded in the [source manifest](sources_manifest.json), with the
[independent review](sources/signed_reference_kernel_review.md) archived.
At the **original Wilson member**
\(j=0,\ S_0=S_W\), its constants use
\(c_{\mathrm{gauge}}=C_{\mathrm{gauge}}=1\). At \(N_0=N\), it gives

\[
|m|\le\frac1{54N^2},\qquad 0<g\le g_*(N),
\qquad
\frac{Z_{\mathrm{abs}}}{Z_{\mathrm{physical}}}\le3,\qquad
0\le\frac{Z_{\mathrm{static}}}{Z_{\mathrm{physical}}}\le3^{r+1}
\tag{15}
\]

for \(r\) adjoint static charges. Its explicit positive endpoint is

\[
g_*=\sqrt{2ea}
 \left[\frac{p_{\mathrm{flat}}(ts)^d}{2H_{\mathrm{Pf}}}\right]^2,
\tag{16}
\]

with precisely the constants of that source's equation (2),
\(V=N^4,\ L=N,\ N_0=N\). These constants depend on the finite original
volume. They are explicit elementary quantities; a rational upper bound
for \(4/g_*^2\) can be certified before the search.
Every symbol inside (16) keeps its source meaning: its \(t\) is distinct
from the current separation \(t=N/3\), and its matrix-norm constant \(M\)
inside \(H_{\mathrm{Pf}}\) is distinct from the next paragraph's
PR81 root-enclosure constant \(M\).

PR81 gives the ordered root in \([-M/N^4,0]\) for fixed \(M\) above the
specified positive root coefficient and all sufficiently large periods.
The exact domain inclusion is

\[
[-M/N^4,0]\subset[-1/(54N^2),0]
\quad\Longleftrightarrow\quad N^2\ge54M.
\tag{17}
\]

For \(N\ge9\) this signed interval also lies inside \(|m|\le1/2592\)
and \(|m|\le1/216\). The unrestricted first-block tree theorem
[at PR73, commit 666f5a0dbfa2b79e97d8958f76fa791bce7504b5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/gap/all_compact_cell_gap.md),
Git blob ff291e441416672ec4dea1d42301fc8ae18b6c9c, proves
\(\operatorname{Re}(D_W(m)+Q^\dagger Q)\ge m+1/108\)
on every compact gauge field. It therefore gives

\[
\operatorname{Re}(D_W(m)+Q^\dagger Q)\ge1/216,
\qquad \|(D_W(m)+Q^\dagger Q)^{-1}\|\le216.
\tag{18}
\]

This concerns the actual lifted first-block matrix, not a physical mass gap.

Restrict the constructive search of section 5 to \(g<g_*(N)/2\), and set
its inherited \(\beta\) floor strictly above \(4/g_*^2\).
This remains a nonempty small-coupling interval at each fixed period.
Under the same strict PR81 leading conditions, eventual success is
unchanged. Section 4 keeps the **entire certified coupling neighborhood**
inside \(g\le g_*(N)\).

Thus a successful physical certificate would simultaneously give the actual
finite-volume Ward root, a mass-response lower bound, the average-sign and
static-charge bounds (15), the complete source bounds of the concurrent
theorem, and the first-block domain (18). This composition is a positive
common-domain statement. It corrects the earlier concern based only on a
negative source interval whose width is a constant times \(g^2\).

The complete source estimate imported here still has its explicit
\(A_{\mathrm{terminal}}(N)B_{\mathrm{source}}\) factor. Its boundedness at
fixed volume is not boundedness for physically rescaled composites as
\(N\) increases. The final-gauge marginal in that source theorem is also
distinct from the retained-fermion scalar body.

## 7. Exact executed control

The test integrates one **complete SU(2) Haar variable** and all twelve
Majorana coordinates. Its six canonical pair coefficients are

\[
m+1,\quad m+2-u_0/4096,\quad m+3,\quad m+4,\quad m+5,\quad m+6 .
\]

Its full external-source polynomial is the product of the six corresponding
pair polynomials. All \(4096\) source subsets are checked; \(64\) are nonzero,
and the fully saturated coefficient is exactly one. This is an auxiliary
algebraic control, not a four-dimensional Wilson lattice.

Use scalar energy \(1-u_0\), \(\beta_0=1\), and Taylor order \(24\).
The two independently integrated coefficients of \(1\) and \(u_0\) are
denoted by \(I_0,I_1\) in this paragraph. The selected complete minors give
the exact quotient and derivative

\[
\mathfrak m(m)=
 \frac{m+I_1/(4096I_0)}{m+1},\qquad
\mathfrak m'(m)=
 \frac{1-I_1/(4096I_0)}{(m+1)^2}.
\tag{19}
\]

The implementation certifies slope at least \(1/2\) on
\([-1/4096,0]\) and retains every sign for

\[
\frac{511}{512}\le\beta'\le\frac{513}{512}.
\tag{20}
\]

At the center its root lies in

\[
-\frac{2014891}{34359738368}
\le m_*\le
-\frac{4029781}{68719476736},
\qquad
\text{interval width}=\frac1{68719476736}.
\tag{21}
\]

The exact uniform exponential tail used is
\(2/853421690463890625\).
The derivative and denominator tests comprise \(34\) strict conditions.

An independent positive Haar series bounds \(I_1/I_0\) and places its
exact root inside (21). Symbolic cancellation independently checks the
whole quotient (19) and its derivative. The replay also verifies
\(\int\operatorname{Tr}(UVU^{-1}V^{-1})/2\,dU\,dV=1/4\)
using all quaternion components.

A separate continuation test imposes the floor
\(\beta_{\min}=1023/1024\). It returns radius \(1/2048\) about one,
and checks that the whole interval remains above that floor.
This exercises the extra domain restriction needed in section 6.

## 8. Fresh scope: PR86, PR89 and the B08 criterion

PR86 at 374981d89e6b3d8f507ba6155529a9525410190b proves a signed magnetic
contact and a nonzero equal-time anticommutator on the common mass interval.
Its own energy-transfer estimate allows that weight to move to unbounded
energies when separated odd propagation vanishes. It supplies no lower bound
for the separated Ward determinant in (1).

PR89 at c1d537708042d4b96cd1ae297a070bdf06e07c67 bounds a positive electric
flux law and the signed first temporal plaquette moment. Its proof leaves
the temporal clover-square and mixed gluino Ward insertions unbounded.
Neither addition changes the certificate hypotheses or establishes a common
running-coupling mass trajectory.

The frozen [B08 criterion at canonical commit
042c354437f8d4571f4065fe6f34ebaf6e3433bc](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/042c354437f8d4571f4065fe6f34ebaf6e3433bc/n1/milestones/catalog.md#b08)
asks for an interacting soft-mass condition and a
required bare trajectory inside the domain of the locality and physical-source
estimates used by the construction. C16's full physical coupling recursion
remains a separate obligation. The present result provides a quantitative
finite-volume certificate method and a valid common finite-volume domain;
it does not provide the needed uniform physical-resolution hierarchy or
identify this chosen Ward zero with the full renormalized interacting mass
coordinate on that hierarchy. No physical lattice certificate has yet been
executed either.

Accordingly the strongest supported contribution is the positive finite-volume
certificate and common-domain theorem above. B08 remains open; no point or
five-point closure is assigned.
