# The original complete current pairings are even in the vacuum angle

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_scope_35`.  
Issue 149 / original Wilson B08. Input: PR166 at
`441e3e58991506885146b25f1708432528c0c093`.

## 1. Physical data and the precise scope of the continuation

Keep the full compact Wilson gauge law and the full adjoint Majorana
field, the canonical oriented Berezin measure, every clover leaf, the
periodic spatial spin structure and antiperiodic temporal spin structure.
Use the original current definitions, scalar readouts and physical
normalization of [PR75, sections 1–3](sources/original_condition.md).
In particular the two original contractions of a complete four by four
spinor matrix are

\[
 \ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\qquad
 \ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G).
 \tag{1}
\]

The six original readouts are \(c_i,s_i,\tau_i\), with i equal to one or
two. Here the indexed \(\tau_i\) is the existing current readout; the
unindexed complex gauge coupling \(\tau=\theta/(2\pi)+4\pi i/g^2\)
is a different object. There is no identification of these symbols.

Fix a real mass and positive inverse coupling in the original interval,
and retain the original separation:

\[
 |m|\le1/2592,\quad \beta=4/g^2>0,\quad
 3\mid N,\quad N\ge6,\quad t=N/3.
 \tag{2}
\]

Multiply the original complete density by \(e^{i\theta Q(U)}\), where Q
is the bounded integer observable constructed from the complete
fundamental Wilson-index data
in [the charge definition](../theta/integer_theta_extension.md). Its
properties used here are

\[
 Q(U)\in\mathbb Z,\qquad |Q(U)|\le4N^4,\qquad
 Q(U^{\mathsf P})=-Q(U).
 \tag{3}
\]

The spatial inversion \(\mathsf P\) sends \((x_0,\mathbf x)\) to
\((x_0,-\mathbf x)\). The charge definition's covariant singular-set
prescription makes the last equality in (3) hold on the entire link space.
No physical field, source coefficient or kernel stratum is removed.

Hats continue to mean the complete unnormalized original coefficients.
At a vacuum angle where the partition is nonzero put

\[
 \widehat c_i(\theta)=Z_N(\theta)c_i(\theta),\quad
 \widehat s_i(\theta)=Z_N(\theta)s_i(\theta),\quad
 \widehat\tau_i(\theta)=Z_N(\theta)\tau_i(\theta),
 \tag{4}
\]

\[
 \begin{aligned}
 \widehat\delta(\theta)
 &=\widehat c_1(\theta)\widehat\tau_2(\theta)
   -\widehat c_2(\theta)\widehat\tau_1(\theta),\\
 P(\theta)
 &=\widehat s_2(\theta)\widehat\tau_1(\theta)
   -\widehat s_1(\theta)\widehat\tau_2(\theta),\\
 \delta(\theta)&=\widehat\delta(\theta)/Z_N(\theta)^2.
 \end{aligned}
 \tag{5}
\]

The algebraically continued quotient is \(\mathfrak m(\theta)=
P(\theta)/\widehat\delta(\theta)\), wherever its denominator is nonzero.
This is the original six-readout formula with the full theta density.
Its identification with the complete renormalized soft mass at nonzero
theta still needs the theta Ward defect and operator-mixing analysis.
The original zero-theta identity is not silently imposed on the changed
density. In particular this note does not remove the distributional
variation of the integer-charge phase at sector interfaces.

**Results.** The partition and all six unnormalized readouts are even
entire functions of theta and are real for real theta. The same holds
for the unnormalized determinant and numerator in (5). All their odd
theta derivatives vanish at theta zero. Their complete signed-density
bounds improve from an exponential difference to a hyperbolic-cosine
difference. An existing absolute determinant margin propagates to an
explicit angle disk with the exact normalized lower factor \(2/9\).
The propagation does not create an absolute determinant margin.

## 2. The Majorana parity phase is necessary

Use the original Clifford convention
\(\gamma_0^2=1\) and \(\gamma_0^T C=-C\gamma_0\). The physical
fermion change accompanying spatial inversion is

\[
 \lambda^{\mathsf P}(x)=i\gamma_0\lambda(\mathsf P x).
 \tag{6}
\]

It acts on every spin and adjoint-color row. The phase i cannot be
dropped: the exact two calculations are

\[
 \gamma_0^T C\gamma_0=-C,\qquad
 (i\gamma_0)^T C(i\gamma_0)=C.
 \tag{7}
\]

Each four-spin block has
\(\det(i\gamma_0)=i^4\det\gamma_0=1\), since \(\gamma_0\) has
two eigenvalues of each sign. A permutation of complete site blocks
has determinant one because each block contains twelve generators.
Consequently (6) preserves the full canonical Berezin orientation.
It also preserves the scalar mass term. The spatial inversion does
not move the temporal seam, and therefore preserves the thermal spin
structure exactly.

On links, spatial inversion is the usual orientation-preserving
transport rule: temporal links are evaluated at the reflected base,
and a spatial link is replaced by the inverse link whose reflected
endpoint becomes its base. The nearest-neighbor Wilson matrix is
therefore conjugated by the complete site action of \(i\gamma_0\).
Equation (7) proves invariance of the complete Majorana action. The
Wilson plaquette action and probability Haar measure are invariant
under the same link transformation.

The complete clover obeys

\[
 \gamma(F^{\mathsf P})(x)
   =\gamma_0\gamma(F)(\mathsf P x)\gamma_0.
 \tag{8}
\]

Every electric plane reverses sign and every magnetic plane retains
its sign. All four leaves of every plane are transformed together.
Using the unchanged definitions
\(\chi=\gamma(F)\lambda\), \(T_0=\gamma_0\chi^E\), and
\(S_0=\gamma_0\chi-2T_0\), equations (6)–(8) give

\[
 \chi^{\mathsf P}(x)=i\gamma_0\chi(\mathsf P x),\qquad
 T_0^{\mathsf P}(x)=i\gamma_0T_0(\mathsf P x),\qquad
 S_0^{\mathsf P}(x)=i\gamma_0S_0(\mathsf P x).
 \tag{9}
\]

The full spatial sum and original temporal centered difference commute
with this transformation. The origin of the probe is fixed by spatial
inversion. Thus for each of the three original sinks, its unintegrated
four by four complete two-source coefficient changes by

\[
 \mathcal G\longmapsto-\gamma_0\mathcal G\gamma_0^T.
 \tag{10}
\]

All sixteen spinor positions in (10) remain. Applying (1) and (7),

\[
 \begin{aligned}
 \operatorname{tr}\{C[-\gamma_0\mathcal G\gamma_0^T]\}
 &=-\operatorname{tr}(\gamma_0^T C\gamma_0\mathcal G)
   =\operatorname{tr}(C\mathcal G),\\
 \operatorname{tr}\{C\gamma_0[-\gamma_0\mathcal G\gamma_0^T]\}
 &=-\operatorname{tr}(\gamma_0^T C\mathcal G)
   =\operatorname{tr}(C\gamma_0\mathcal G).
 \end{aligned}
 \tag{11}
\]

The full six scalar densities are parity even. The same change with
the insertion replaced by one proves the vacuum statement. Combining
(3) with the exact change of variables gives

\[
 \begin{gathered}
 Z_N(-\theta)=Z_N(\theta),\\
 \widehat c_i(-\theta)=\widehat c_i(\theta),\quad
 \widehat s_i(-\theta)=\widehat s_i(\theta),\quad
 \widehat\tau_i(-\theta)=\widehat\tau_i(\theta).
 \end{gathered}
 \tag{12}
\]

The identities hold for complex theta and, on their original analytic
domains, complex m and beta. Mass and inverse-coupling differentiation
therefore preserves (12), including the complete differentiated density
and all source contacts. Arbitrary source coefficients are not asserted
to be parity even: they obey the full transformed-source identity in
the charge-definition note. No coefficient has been omitted.

## 3. Reality follows from a complete fixed-background calculation

Reality does not follow by importing a positive transfer representation
at nonzero theta. The needed original fixed-background identity is
proved in [the complete two-parameter response, section 1.1](sources/coupled_physical_response.md).
Its Berezin change of variables acts by \(C\gamma_5\) on every
four-spin block. It fixes U, has determinant one and, at real m, obeys

\[
 (C\gamma_5)^T C\overline{D_W(U)}(C\gamma_5)=C D_W(U),
 \tag{13}
\]

\[
 \begin{aligned}
 \overline{\mathcal G^\Phi(U)}
  &=(C\gamma_5)\mathcal G^\Phi(U)(C\gamma_5)^T,\\
 (C\gamma_5)^T\overline C(C\gamma_5)&=C,\\
 (C\gamma_5)^T\overline{C\gamma_0}(C\gamma_5)&=C\gamma_0.
 \end{aligned}
 \tag{14}
\]

Here \(\mathcal G^\Phi(U)\) is the complete Berezin coefficient at
fixed U, before its Haar integration. The pinned proof applies at this
stage because the change of variables never changes U; its displayed
Haar integral can simply be left unperformed. The original adjoint
link matrices and every clover coefficient are real. Equations
(13)–(14) are polynomial Berezin identities on every physical kernel
stratum, and use no background inverse.

Cyclicity of the full spin trace in (14) proves that each original
scalar density in (11) is real. The same substitution with insertion
one proves the vacuum density real, without requiring it positive
at each U. Pairing each U with its reflected configuration changes the
phase into \(\cos(\theta Q(U))\). Hence at real m and beta,

\[
 \begin{gathered}
 Z_N(\theta),\ \widehat c_i(\theta),\ \widehat s_i(\theta),\
 \widehat\tau_i(\theta),\ \widehat\delta(\theta),\ P(\theta)
 \quad\hbox{are real for real }\theta,\\
 \partial_\theta^{2k+1}Z_N(0)
 =\partial_\theta^{2k+1}\widehat c_i(0)
 =\partial_\theta^{2k+1}\widehat s_i(0)
 =\partial_\theta^{2k+1}\widehat\tau_i(0)=0
 \quad(k\ge0).
 \end{gathered}
 \tag{15}
\]

Normalized coefficients and the quotient inherit reality and evenness
on their nonzero-denominator domains. This supplies no positivity of
the full nonzero-theta thermal functional.

## 4. Exact full-source measures and their angle responses

For any original finite source insertion, first perform its complete
Berezin integral, with the original fixed ordering, and include the
original real gauge weight. This defines a finite signed or complex
measure on the full compact link space. Denote it by \(d\widehat O\).
Its total variation, written \(\|\widehat O\|_{\rm TV}\), is the
integral of the absolute value of that complete coefficient. No
absolute value is substituted in the physical functional itself.
Compactness and polynomiality of the full Berezin coefficient make
this norm finite at the fixed regulator. In particular \(dZ_N\) is
the full vacuum measure and the original hat symbols in (4) label the
corresponding complete current measures.

For every complex theta and integer k at least zero,

\[
 \widehat O(\theta)=\int e^{i\theta Q(U)}d\widehat O(U),\qquad
 \partial_\theta^k\widehat O(\theta)
   =i^k\int Q(U)^k e^{i\theta Q(U)}d\widehat O(U),
 \tag{16}
\]

\[
 \begin{aligned}
 |\partial_\theta^k\widehat O(\theta)|
 &\le(4N^4)^k e^{4N^4|\operatorname{Im}\theta|}
                   \|\widehat O\|_{\rm TV},\\
 |\widehat O(\theta)-\widehat O(0)|
 &\le(e^{4N^4|\theta|}-1)\|\widehat O\|_{\rm TV}.
 \end{aligned}
 \tag{17}
\]

These are statements for every finite source degree, including saturated
zero-mode coefficients and every original source contact. Their proof
uses dominated differentiation with the complete bounded charge, not a
fermion propagator. For the vacuum and the six readouts proved parity
even above, the stronger exact representation and bound are

\[
 \widehat O(\theta)=\int\cos(\theta Q(U))d\widehat O(U),\qquad
 |\widehat O(\theta)-\widehat O(0)|
 \le[\cosh(4N^4|\theta|)-1]\|\widehat O\|_{\rm TV}.
 \tag{18}
\]

Indeed the even Taylor series gives
\(|\cos z-1|\le\sum_{j\ge1}|z|^{2j}/(2j)!=\cosh|z|-1\).
There is no truncation of this series or of the physical source.

On any nonzero-vacuum domain, every normalized coefficient has the exact
full derivative recurrence

\[
 \partial_\theta^k O(\theta)
 =\frac{1}{Z_N(\theta)}\left[
   \partial_\theta^k\widehat O(\theta)
   -\sum_{j=1}^{k}\binom{k}{j}
     [\partial_\theta^j Z_N(\theta)]
     [\partial_\theta^{k-j}O(\theta)]\right]
 \quad(k\ge1).
 \tag{19}
\]

This retains every normalization derivative. No evenness is used for a
general O.

## 5. Both independent histories in the determinant are essential

Each factor of (5) is a separately integrated full coefficient. Fubini's
theorem for finite complex measures therefore gives exactly

\[
 \begin{aligned}
 \widehat\delta(\theta)
 =\int\!\int e^{i\theta[Q(U)+Q(V)]}
 \bigl[&d\widehat c_1(U)d\widehat\tau_2(V)\\
       &-d\widehat c_2(U)d\widehat\tau_1(V)\bigr],\\
 P(\theta)
 =\int\!\int e^{i\theta[Q(U)+Q(V)]}
 \bigl[&d\widehat s_2(U)d\widehat\tau_1(V)\\
       &-d\widehat s_1(U)d\widehat\tau_2(V)\bigr].
 \end{aligned}
 \tag{20}
\]

U and V are independent complete gauge histories. They are not set
equal. The phase contains their charge sum, whose absolute value is
bounded by \(8N^4\). Simultaneous spatial inversion of both histories
and (11) turn the exponential in (20) into its full cosine. Thus

\[
 \begin{aligned}
 |\widehat\delta(\theta)-\widehat\delta(0)|
 \le{}&[\cosh(8N^4|\theta|)-1]\\
 &\times\bigl(
 \|\widehat c_1\|_{\rm TV}\|\widehat\tau_2\|_{\rm TV}
 +\|\widehat c_2\|_{\rm TV}\|\widehat\tau_1\|_{\rm TV}\bigr),\\
 |P(\theta)-P(0)|
 \le{}&[\cosh(8N^4|\theta|)-1]\\
 &\times\bigl(
 \|\widehat s_2\|_{\rm TV}\|\widehat\tau_1\|_{\rm TV}
 +\|\widehat s_1\|_{\rm TV}\|\widehat\tau_2\|_{\rm TV}\bigr).
 \end{aligned}
 \tag{21}
\]

Every theta derivative follows by multiplying the same two-history
integrand by \(i^k[Q(U)+Q(V)]^k\). In particular its absolute bound
uses \((8N^4)^k e^{8N^4|\operatorname{Im}\theta|}\) times the same
full norm sum. Replacing (20) by a single-history integral would change
the physical determinant and its charge response.

The second normalized determinant derivative displays both complete
normalization contributions explicitly:

\[
 \begin{aligned}
 \partial_\theta^2\delta(0)
 ={}&-\frac1{Z_N(0)^2}\int\!\int[Q(U)+Q(V)]^2
  [d\widehat c_1(U)d\widehat\tau_2(V)
    -d\widehat c_2(U)d\widehat\tau_1(V)]\\
 &+\frac{2\delta(0)}{Z_N(0)}\int Q(U)^2dZ_N(U).
 \end{aligned}
 \tag{22}
\]

The exact second derivative of the original quotient, where
\(\widehat\delta(0)\ne0\), is

\[
 \begin{aligned}
 \partial_\theta^2\mathfrak m(0)
 =-\frac1{\widehat\delta(0)}\int\!\int[Q(U)+Q(V)]^2
 \bigl[&d\widehat s_2(U)d\widehat\tau_1(V)
       -d\widehat s_1(U)d\widehat\tau_2(V)\\
       &-\mathfrak m(0)
       \{d\widehat c_1(U)d\widehat\tau_2(V)
        -d\widehat c_2(U)d\widehat\tau_1(V)\}\bigr].
 \end{aligned}
 \tag{23}
\]

The common partition cancels in the quotient, while its two independent
integrals do not. All odd derivatives in (22)–(23)'s underlying even
functions vanish at the origin. Higher derivatives retain the full
Leibniz quotient recurrence with denominator \(\widehat\delta\), in
the same form as (19).

## 6. An absolute margin propagates with exact factor two ninths

At the real base point, the previously proved original thermal
normalization gives \(Z_N(0)>0\). Suppose additionally that the
original physical determinant there is nonzero. Let r be any positive
number satisfying both explicit inequalities

\[
 [\cosh(4N^4r)-1]\|Z_N\|_{\rm TV}\le\tfrac12Z_N(0),
 \tag{24}
\]

\[
 \begin{aligned}
 &[\cosh(8N^4r)-1]
 \bigl(\|\widehat c_1\|_{\rm TV}\|\widehat\tau_2\|_{\rm TV}
       +\|\widehat c_2\|_{\rm TV}\|\widehat\tau_1\|_{\rm TV}\bigr)\\
 &\hspace{35mm}\le\tfrac12 Z_N(0)^2|\delta(0)|.
 \end{aligned}
 \tag{25}
\]

Both right sides are strictly positive, and all norms are finite, so
such an r exists. These are explicit conditions on the full integrated
physical quantities; no unknown sign cancellation is suppressed.
For every \(|\theta|\le r\), equations (18) and (21) give

\[
 \tfrac12Z_N(0)\le|Z_N(\theta)|\le\tfrac32Z_N(0),\qquad
 |\widehat\delta(\theta)|\ge\tfrac12Z_N(0)^2|\delta(0)|,
 \tag{26}
\]

\[
 \boxed{\displaystyle
  |\delta(\theta)|\ge
  \frac{Z_N(0)^2|\delta(0)|/2}{[3Z_N(0)/2]^2}
  =\frac29|\delta(0)|.}
 \tag{27}
\]

For a closed-form choice, \(\operatorname{arcosh}x=
\log(x+\sqrt{x^2-1})\) for real \(x\ge1\) denotes the nonnegative
inverse of the hyperbolic cosine. One may take

\[
 \begin{aligned}
 r=\min\Bigg\{&\frac1{4N^4}\operatorname{arcosh}
       \left(1+\frac{Z_N(0)}{2\|Z_N\|_{\rm TV}}\right),\\
 &\frac1{8N^4}\operatorname{arcosh}\left(
  1+\frac{Z_N(0)^2|\delta(0)|}
   {2[\|\widehat c_1\|_{\rm TV}\|\widehat\tau_2\|_{\rm TV}
      +\|\widehat c_2\|_{\rm TV}\|\widehat\tau_1\|_{\rm TV}]}
                            \right)\Bigg\}.
 \end{aligned}
 \tag{28}
\]

The second denominator in (28) cannot vanish under the nonzero-
determinant assumption: its vanishing would force both products
defining \(\widehat\delta(0)\) to vanish. The first denominator is
positive because \(\|Z_N\|_{\rm TV}\ge Z_N(0)>0\).

The full finite normalized source hierarchy is holomorphic on this
disk. For every original coefficient and every integer k at least zero,
Cauchy's formula on its boundary and (17),(26) give

\[
 |\partial_\theta^k O(0)|
 \le\frac{2k!e^{4N^4r}\|\widehat O\|_{\rm TV}}
              {Z_N(0)r^k}.
 \tag{29}
\]

Equation (29) applies to all coefficients, whether or not they are
parity even. Each bound is at its fixed source degree and fixed
regulator; no common infinite-cutoff source norm is asserted.

If the hypotheses of (24)–(25) hold uniformly for every m on a specified
real tuning interval, the same r gives (27) on that whole interval.
This is a transport of an already proved domain and margin. A
noncritical point obtained by genericity does not become a critical
domain through (27), and (28) cannot be evaluated at a physical scale
until its absolute determinant input has been supplied.

## 7. Local roots of the continued quotient: exact conditional response

Suppose a real base mass strictly inside the cap,
\(-1/2592<m<1/2592\), satisfies
\(P(m,0)=0\), \(\widehat\delta(m,0)\ne0\), and
\(\partial_mP(m,0)\ne0\). The finite source polynomial is analytic
in mass and theta. The analytic implicit function theorem gives a
unique local complex analytic mass branch through that zero. The
coefficients obey complex-conjugation symmetry at real beta, so
uniqueness gives \(m_*(\overline\theta)=\overline{m_*(\theta)}\).
Consequently the branch is real for real theta and stays inside the
real cap after shrinking its real angle interval. Its complex values
remain in a complex neighborhood of the base mass. Since P is even
in theta, uniqueness proves that the mass branch is even. Its first
angle derivative vanishes, and
implicit differentiation gives exactly

\[
 \left.\frac{d^2m_*(\theta)}{d\theta^2}\right|_{\theta=0}
 =-\frac{\partial_\theta^2P(m_*(0),0)}
          {\partial_mP(m_*(0),0)}
 =\frac{\displaystyle\int\!\int[Q(U)+Q(V)]^2
    [d\widehat s_2(U)d\widehat\tau_1(V)
     -d\widehat s_1(U)d\widehat\tau_2(V)]}
        {\partial_mP(m_*(0),0)}.
 \tag{30}
\]

The existing [compact Ward-root theorem](sources/compact_ward_root.md)
and its [distinct review](sources/ward_review.md) supply these base
conditions at every sufficiently large fixed period and sufficiently
small positive coupling depending on that period. Thus they also
supply actual local angle continuations of those finite-period zeros
of the original six-readout formula. The available weak-coupling
threshold and angle neighborhood may depend on N. This corollary
does not assert the prescribed simultaneous running sequence, an
angle-independent domain, or identification with the full nonzero-
theta renormalized soft mass.

## 8. Acceptance boundary

The independent-history formula, full parity/reality calculation and
exact theta response are new bounded results for the stated extended
functional. The absolute determinant in (25) remains an input.
The earlier theta-zero response bounds and finite regular domains
are not credited again. The implication in (27) does not reverse.
In particular it supplies neither the actual critical-domain margin
required by B08.2.2 nor the simultaneous physical tuning required by
B08.3. No score change is proposed by this note.

At nonzero theta the full source action has an additional gauge-phase
variation. An argument for supersymmetry restoration must retain it,
the complete source family and every allowed mixing channel. The
bounded angle extension and the zero-theta positive-transfer proof
are distinct analytic statements about their specified densities.
