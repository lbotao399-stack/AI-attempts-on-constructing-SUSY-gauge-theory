# The complete canonical source functional with its original curvature powers

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, sources agent.
Issue 107, child of Issue 104; task stage41-physical-20261125.
Canonical input: 2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb.
Separate AI mathematical review is required before integration.

The original canonical fermion radius remains \(h=2\). Every Majorana
degree, external coefficient, contact and saturated coefficient remains.
The new estimate controls the actual complete signed functional, with
arbitrary joint spacetime gauge coefficients. Its constant is independent
of volume on a specified shallow negative-mass window, and on the entire
nonnegative-mass interval. The two original clovers retain their \(g^2\)
factor. The displaced interacting critical window is not thereby controlled.

## 1. Exact inputs and the complete coefficient norm

Use the compact unfluxed four-dimensional Wilson–Majorana theory on
the \(N^4\) torus, \(N\ge3\), with periodic space and antiperiodic time.
Write \(V=N^4\), retain the original canonical mass \(m>-1\), and take
\(0<g\le1\), \(\beta=4/g^2\). Every original compact link and all
\(12V\) Majorana generators remain integrated. The charge form \(C\)
and oriented Berezin normalization are unchanged.

The complete canonical companion of the frozen
[C10 norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/joint_density_norm.md)
is the compact supremum of the absolute coefficient sum with weight
\(2^d\) on Majorana degree \(d\), multiplied by the actual prescribed
positive radii of all external tags. The scalar degree is included.
It is submultiplicative. It is stronger than the invariant exterior
decomposition norm; the theorem below concerns this canonical metric
and does not reverse that comparison.

Let \(Q(U,\lambda;\eta)\) be any full polynomial with these gauge-dependent
coefficients. Commuting composite-source tags may be included through
their complete absolute Taylor norm where that norm converges.
Write \(\|Q\|_{2,\rho}\) for this entire canonical norm and
\(\|\cdot\|_\rho\) for the complete external coefficient norm.
These are the existing norms, rather than a new observable or field
normalization. Gauge dependence may involve all spacetime links.

The pointwise input is
[PR97, equation (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_temporal_clover_sources/README.md).
For a positive comparison mass \(m'\), with
\(0\le\delta=m'-m\le2m'\), the complete ordered \(2k\)-row coefficient
obeys

\[
 |P_{m,R}(U)|
 \le P_{m'}(U)(1+\delta/m')^k
       \prod_{j=1}^{2k}\|R_j(H')^{-1/2}\|_2,
 \qquad H'=K_{\rm s}+m'I>0.
 \tag{1}
\]

Here \(K_{\rm s}=\tfrac12\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)\) is the
complete spacetime scalar Wilson form, including the thermal seam.
The positive quantity \(P_{m'}\) is the oriented vacuum Pfaffian at
the comparison mass. The numerator on the left is still the original
mass-\(m\) source coefficient.

The proof of (1) uses the contraction \(D_W(m)D_W(m')^{-1}\).
Its skew charge form has paired singular values; multiplying the
source covariance estimate by the full vacuum Pfaffian cancels the
selected inverse singular values. The equality of the complete
polynomials extends the bound through every original Pfaffian zero.
Its hypotheses use \(H'\ge m'I\) and \(0\le\delta\le2m'\), not the
old small signed interval. Thus the same pointwise argument applies
for every real \(m>-1\) in the choice below.

For the integrated comparison use
[the original canonical normalization, equations (5), (7)–(8)](../../stage45_curved_20261124/mass/wilson_mass_normalization.md):

\[
 1\le\frac{Z_{m'}}{Z_m}
 \le\left(1+\frac{\delta}{1+m}\right)^{6V},
 \qquad
 Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0,
 \qquad
 0\le\frac{Z_m'}{Z_m}\le\frac{6V}{1+m}.
 \tag{2}
\]

All partitions in (2) have the original thermal spin structure and
the same gauge weight. These inequalities hold throughout \(m>-1\).
The comparison mass is a bounding device; it does not replace the
physical mass in the expectation.

## 2. A uniform diagonal Green bound with exact constants

Choose

\[
 m'=|m|+\frac{64}{V},\qquad
 \delta=2[-m]_++\frac{64}{V},
 \qquad [-m]_+=\max(0,-m).
 \tag{3}
\]

Then \(m'>0\) and \(0\le\delta\le2m'\). In the original small interval,
\(m'\le1/2592+64/81<1\); the proof also applies for larger positive
comparison masses.

The unitary-transport expansion of the covariant heat kernel gives

\[
 \|(H'^{-1})_{xx}\|
 \le \frac1{N^4}
 \sum_{p\ {\rm all\ periodic\ momenta}}
 \frac1{m'+2\sum_{\mu=0}^3\sin^2(p_\mu/2)}.
 \tag{4}
\]

This bounds the full spin-color diagonal block. The original spin
seam has unit norm on each path and is retained before the bound.
The periodic scalar sum is only the positive majorant in (4).

Separate its zero momentum term, which is at most \(1/64\). For the
other terms choose centered integer representatives
\(|n_\mu|\le\lfloor N/2\rfloor\). The elementary sine inequality gives

\[
 2\sum_\mu\sin^2(\pi n_\mu/N)\ge\frac{8|n|^2}{N^2}.
 \tag{5}
\]

For an integer shell \(j=\max_\mu|n_\mu|\), the enclosing full cube has
exactly

\[
 (2j+1)^4-(2j-1)^4=64j^3+16j
 \tag{6}
\]

points. At an even period its boundary may count some representatives
twice; this enlarges an upper bound. Put \(H=\lfloor N/2\rfloor\).
Equations (5)–(6) give

\[
 \begin{aligned}
 \frac1{N^4}\sum_{p\ne0}
 \frac1{2\sum_\mu\sin^2(p_\mu/2)}
 &\le\frac{4H(H+1)+2\sum_{j=1}^Hj^{-1}}{N^2}\\
 &\le1+\frac1H+\frac1{2H^2}\sum_{j=1}^H\frac1j
 \le\frac{505}{384}.
 \end{aligned}
 \tag{7}
\]

The last expression decreases for every integer \(H\ge4\). Indeed its
decrease from \(H\) to \(H+1\) equals

\[
 \frac1{H(H+1)}
 +\frac{(2H+1)\sum_{j=1}^Hj^{-1}}{2H^2(H+1)^2}
 -\frac1{2(H+1)^3}>0.
 \tag{8}
\]

At \(H=4\), the value is
\(1+1/4+(25/12)/32=505/384\). This proves (7) for \(N\ge8\).

For the remaining periods, count the momenta by the number of nonzero
coordinates. For \(3\le N\le5\), use
\(\sin(\pi/N)\ge2/N\); for \(N=6,7\), concavity on
\([0,\pi/6]\) gives \(\sin(\pi/N)\ge3/N\). The respective bounds are

\[
 \frac{4(N-1)+3(N-1)^2+\tfrac43(N-1)^3+\tfrac14(N-1)^4}
 {8N^2}
 \quad\hbox{and}\quad
 \frac{4(N-1)+3(N-1)^2+\tfrac43(N-1)^3+\tfrac14(N-1)^4}
 {18N^2}.
 \tag{8a}
\]

Their exact values are

| \(N\) | Nonzero-momentum upper bound |
|---|---:|
| \(3\) | \(13/27\) |
| \(4\) | \(381/512\) |
| \(5\) | \(16/15\) |
| \(6\) | \(5015/7776\) |
| \(7\) | \(124/147\) |

All five are strictly less than \(505/384\). The coordinating agent
supplied this finite-period extension; the sources agent checked
each rational value independently. Consequently, for every \(N\ge3\),

\[
 \boxed{\ \|(H'^{-1})_{xx}\|\le
        \frac1{64}+\frac{505}{384}=\frac{511}{384}.\ }
 \tag{9}
\]

Every momentum, including the zero mode, has been accounted for.
No physical field has been restricted to a mode subspace.

## 3. Every original coefficient at the unchanged radius two

A canonical row is supported at one original site and has Euclidean
norm one. Applying (1) and (9) to all \(2k\) such rows gives, at every
original compact field,

\[
 |P_{m,I}(U)|\le P_{m'}(U)
          \left(\frac{511}{128}\right)^k,\qquad 0\le k\le6V.
 \tag{10}
\]

Here \(I\) labels the complete ordered canonical insertion; it does
not label a replacement integration. Odd coefficients vanish exactly.
The fully saturated coefficient is retained even where \(P_m=0\).
The crucial original-radius calculation is

\[
 \frac{(511/128)^k}{2^{2k}}
       =\left(\frac{511}{512}\right)^k\le1 .
 \tag{11}
\]

Let \(J=[m_-,m_+]\subset(-1,\infty)\) be a fixed real mass interval.
For this note the improved existing terminal constant is

\[
 A_{\rm terminal}
 =\left(1+
 \frac{64/V+2[-m_-]_+}{1+m_-}\right)^{6V}.
 \tag{12}
\]

The expression inside (12), with \(m\) in place of \(m_-\), decreases
as \(m\) increases on both sides of zero. Thus (2), followed by the
complete coefficient sum in (10)–(11), proves

\[
 \boxed{\quad
 \|\langle Q\rangle_m\|_\rho
       \le A_{\rm terminal}\|Q\|_{2,\rho},
       \qquad m\in J .
 \quad}
 \tag{13}
\]

The corresponding inequality before the compact gauge supremum
keeps the positive measure \(P_{m'}e^{-S_W/g^2}dU/Z_{m'}\). Consequently
arbitrary joint gauge spectators and any gauge-dependent coefficient
of \(Q\) are allowed. No time-word operator norm has been substituted
for the canonical coefficient metric.

### Full mass range versus a volume-independent window

For every \(m>-1\), the fixed-mass version of (12) obeys

\[
 A_{\rm terminal}(m)
 \le\exp\!\left[\frac{384+12V[-m]_+}{1+m}\right].
 \tag{14}
\]

On the unchanged physical interval \(|m|\le1/2592\), if
\(m\ge-A/V\) for a fixed \(A\ge0\), the entire functional therefore
has the volume-independent bound

\[
 A_{\rm terminal}(m)
 \le\exp\!\left[\frac{2592(384+12A)}{2591}\right].
 \tag{15}
\]

The \(A\) in (15) is the original shallow-window constant of PR97.
For a negative displacement of order \(g^2\) with \(Vg^2\) unbounded,
the cost in (14) remains. Equations (13)–(15) do not remove it.

At nonnegative mass a useful sharper choice is \(m'=m+2/V\). Then
\(\delta/m'\le1\), the diagonal bound is \(697/384\), and the paired
source factor is \(697/192\). Its original-radius ratio is
\(697/768<1\). Thus the full nonnegative-mass functional satisfies

\[
 \boxed{\quad
 \|\langle Q\rangle_m\|_\rho
 \le \left(1+\frac2{V(1+m)}\right)^{6V}\|Q\|_{2,\rho}
 \le e^{12/(1+m)}\|Q\|_{2,\rho},\qquad m\ge0 .
 \quad}
 \tag{16}
\]

This is a direct coefficient theorem, not an assumption of small
interaction or of pointwise positivity at the original signed mass.

## 4. The original \(g\) and \(g^2\) curvature factors

At the positive comparison mass, the entire spacetime gauge marginal
is a probability law. Its one-orientation pressure tilt by
\((\beta/2)\sum_p u_p\), \(u_p=1-\operatorname{tr}_{\mathbf2}U_p/2\),
has partition ratio at most

\[
 \left(\frac{m'+8}{1+m'}\right)^{6V}2^{3V/2}
 \le 2^{39V/2}.
 \tag{17}
\]

The numerator uses the complete bound
\(P_{m'}\le(m'+8)^{6V}\); the denominator uses the stronger physical
lower bound in (2). The pure-gauge factor \(2^{3V/2}\) is
[the exact one-plane convolution comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_signed_magnetic_contact/README.md),
section 3. It follows from
\(\lambda_l(\beta/2)\le2^{3/2}\lambda_l(\beta)\), with the same Haar
normalization; only the auxiliary pure-gauge transfer is rotated.
Thus Jensen and translation invariance give

\[
 \mathbb E_{m'}u_p\le\frac{39\log2}{\beta}.
 \tag{18}
\]

For the original clover, use the quaternion convention
\(U_p=q_{p,0}I+2q_p^aT_a\), with the original color generators
\(T_a=-i\sigma_a/2\). Its full color vector is
\(F_{\mu\nu}^a(x)=\tfrac12\sum_{\text{four leaves}}q_p^a\).
Thus its sign follows the displayed convention, and

\[
 |F_{\mu\nu}(x)|^2
 \le\sum_{\text{four leaves}}|q_p|^2
 \le2\sum_{\text{four leaves}}u_p,
 \qquad
 \mathbb E_{m'}|F_{\mu\nu}(x)|^2
       \le78\log2\,g^2 .
 \tag{19}
\]

This applies to every one of the six planes. Cauchy–Schwarz gives,
for arbitrary positions and planes, including coincidences,

\[
 \mathbb E_{m'}|F_{\mu\nu}(x)|\le\sqrt{78\log2}\,g,\qquad
 \mathbb E_{m'}|F_{\mu\nu}(x)||F_{\rho\sigma}(y)|
                     \le78\log2\,g^2 .
 \tag{20}
\]

Keeping these factors inside the positive comparison expectation
until after (10) proves, for any bounded color contractions and the
entire \(Q\), the same (13) with the appropriate factors
\(\sqrt{78\log2}\,g\) or \(78\log2\,g^2\) multiplying its right side.
The contractions cost their actual coefficient norm. Arbitrary
additional jointly gauge-dependent coefficients remain in \(Q\).
All its Majorana and external degrees are still summed.

For a curvature–gluino row, (9) controls any full spin-color row at
its site, without a coordinate expansion of that inserted spinor.
An extra such row costs
\(\sqrt{511/128}\,|F_{\mu\nu}|\); two cost
\((511/128)|F_{\mu\nu}||F_{\rho\sigma}|\). The remaining complete
canonical polynomial still contributes the contracting factors
\((511/512)^k\). These row estimates will be used below.

## 5. Every mass mark and the original physical zero-free disk

The mass and all other inputs are differentiated in the original
canonical convention, at fixed gauge coupling. The full mass
insertion is

\[
 -\frac12\sum_y\lambda(y)^TC\lambda(y).
 \tag{21}
\]

At each site the local unitary skew charge form has six unit pairs.
An invertible local unitary change of all spin-color coordinates
gives its full exterior decomposition. It preserves the single-site
row bound (9), and every pair costs \(511/128\) in (10).
There are exactly \(6V\) such pairs. Inserting their complete sum,
then differentiating the physical denominator by (2), proves

\[
 \boxed{\quad
 \|\partial_m\langle Q_m\rangle_m\|_\rho
 \le A_{\rm terminal}\left[
 \|\partial_m Q_m\|_{2,\rho}
 +6V\left(\frac{511}{128}+\frac1{1+m_-}\right)
                  \|Q_m\|_{2,\rho}\right].
 \quad}
 \tag{22}
\]

The local unitary calculation decomposes only the mass insertion;
the coefficients of \(Q_m\) keep their original canonical basis and
norm. No unitary invariance of the canonical entry norm is assumed.

The same inequality keeps the \(g\) or \(g^2\) factor in (20) for
mass-independent clover coefficients. Explicitly mass-dependent
sources require the displayed full product rule. Coincident marks
and full saturation are retained. This proof differentiates the
original functional, not the mass-dependent comparison measure.

The all-order vacuum input is precisely
[PR93, local_mass_sources.md, equations (13)–(17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md),
blob e6b20fe67c6b3eb77cd533cd5a42bbae62d88544. Its section 1 assumes
every real \(m>-1\), and its equations (9)–(12) retain the original
thermal Fock normalization. Set all site shifts equal to the same
complex \(z\). Its exact complete polynomial gives

\[
 \left|\frac{Z_{m+z}}{Z_m}-1\right|
 \le\left(1+\frac{|z|}{1+m}\right)^{6V}-1 .
 \tag{23}
\]

In particular, on the entire closed disk
\(|z|\le(1+m)/(48V)\),

\[
 |Z_{m+z}|\ge\frac67Z_m .
 \tag{24}
\]

Indeed \((1+1/(48V))^{6V}\le e^{1/8}<8/7\).
No zero-free statement about an individual background Pfaffian is used.

For the numerator expand the complete mass exponential in (21).
Choosing \(j\) distinct local mass pairs costs
\(\binom{6V}{j}(511|z|/128)^j\). Every original source term terminates
at its exact Grassmann degree, and enlarging that finite sum to all
\(0\le j\le6V\) gives

\[
 \frac1{Z_m}\left\|
  \int e^{-S(m+z)}Q\,dU\,d_C\lambda\right\|_\rho
 \le A_{\rm terminal}
       \left(1+\frac{511}{128}|z|\right)^{6V}\|Q\|_{2,\rho}.
 \tag{25}
\]

Here \(Q\) is independent of the shifted mass. The complete numerator
at full source saturation is constant in \(z\), while its normalized
coefficient still has the denominator (24). The same derivation retains
each of the curvature factors in (20).

Combining (24)–(25) and applying Cauchy's formula proves every normalized
mass derivative, for every integer \(r\ge0\):

\[
 \boxed{\quad
 \|\partial_m^r\langle Q\rangle_m\|_\rho
 \le\frac{7r!}{6}\,A_{\rm terminal}
 \left(\frac{48V}{1+m}\right)^r
 \exp\!\left[\frac{511(1+m)}{1024}\right]\|Q\|_{2,\rho}.
 \quad}
 \tag{26}
\]

Thus the coordinate \(Vm=N^4m\) has a volume-independent complex
disk and all derivative bounds on the window (15), with \(m\) in
the fixed original interval. The first derivative there has the
sharper constant in (22) divided by \(V\).
This is the shallow ordered-root mass coordinate. For a physical
dimension-one mass coordinate \(Nm\), (22) still loses \(N^3\) per
derivative; for the coupling coordinate \(m/g^2\) it still loses
\(Vg^2\). No critical mass-response estimate in those coordinates
has been inferred.

## 6. All six original Ward amplitudes

Keep the original full-probe prescription of
[PR75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
authored by Claude Code (Anthropic, claude-fable-5-2) under Li Botao.
The four-component currents, their complete clovers and the two
trace contractions remain

\[
 \begin{aligned}
 s_i&=\ell_i\langle(\partial_0^cS_0)_t\chi(0)\rangle,&
 \tau_i&=\ell_i\langle(\partial_0^cT_0)_t\chi(0)\rangle,&
 c_i&=\ell_i\langle\chi_t\chi(0)\rangle,\\
 \ell_1(G)&=\operatorname{tr}(CG),&
 \ell_2(G)&=\operatorname{tr}(C\gamma_0G),&
 t&=N/3,\quad i=1,2 .
 \end{aligned}
 \tag{27}
\]

Here \(N\ge6\), \(3\mid N\), and \(V_s=N^3\) is the number of sites per spatial
slice. Both trace contraction matrices are unitary. Resolve a trace
into its four full spinor rows, with the unitary contraction absorbed
into one of them. Each \(\chi\) or \(S_0\) row contains all six planes;
each \(T_0\) row contains all three electric planes. The centered time
difference has two coefficients of magnitude one half. Equations
(19)–(20), with the two additional gluino rows, therefore give

\[
 \boxed{\begin{aligned}
 |s_i|,\ |c_i|
 &\le A_{\rm terminal}g^2
       4\cdot6^2\frac{511}{128}(78\log2)V_s,\\
 |\tau_i|
 &\le A_{\rm terminal}g^2
       4\cdot3\cdot6\frac{511}{128}(78\log2)V_s .
 \end{aligned}}
 \tag{28}
\]

The identical coefficients bound the corresponding linear functional
with an arbitrary complete canonical insertion \(Q\), multiplied by
\(\|Q\|_{2,\rho}\). Its mass derivative obeys (22) with the same
curvature factor. These are actual physical bounds at the original
mass, not free or compact-limit amplitudes. They neither lower-bound
the signed Ward determinant nor establish a relative Ward cancellation.

## 7. A curvature-preserving perturbation corollary

First let the full even interaction factor \(R_m(U,\lambda)\) be
source-free, with all its fermion degrees and scalar term retained.
Suppose its actual canonical budgets are
\(\|R_m-1\|_2\le r\), \(\|\partial_mR_m\|_2\le w\) on \(J\), and
\(A_{\rm terminal}r<1\). The perturbed normalized functional has
denominator \(\langle R_m\rangle_m\), of modulus at least
\(1-A_{\rm terminal}r\). Its six insertions are exactly (27).

For each of \(s_i,c_i\), the actual-minus-reference value error is
bounded by

\[
 \frac{A_{\rm terminal}(1+A_{\rm terminal})r}
      {1-A_{\rm terminal}r}
 \,g^2\,4\cdot6^2\frac{511}{128}(78\log2)V_s .
 \tag{29}
\]

Its complete original mass-derivative error is bounded by

\[
 \begin{aligned}
 &\frac{A_{\rm terminal}g^2\,4\cdot6^2(511/128)(78\log2)V_s}
       {(1-A_{\rm terminal}r)^2}\\
 &\quad\times\left[
 6V\left(\frac{511}{128}+\frac1{1+m_-}\right)
 r(1+2A_{\rm terminal}-A_{\rm terminal}^2r)
 +(1+A_{\rm terminal})w\right].
 \end{aligned}
 \tag{30}
\]

For \(\tau_i\), replace one of the two factors six by three. These
are direct applications of the exact quotient-difference calculation
in [the preceding comparison, equations (7)–(10)](../../stage41_ward_20261124/sources/canonical_norm_ward_comparison.md).
The reference Ward functional now has the proved \(g^2\) bound (28).
No new root lemma is being postulated.

### Source-dependent factors and every contact

For a complete source-dependent \(R_m(U,\lambda;\eta)\), an unweighted
source-free norm bound cannot imply (29). A pure quadratic external
contact can change a Ward amplitude while leaving the entire action
and partition unchanged. Such contacts must be included with their
actual scaling.

A precise sufficient budget uses the same canonical \(h=2\) norm
with the four Ward source spinors' radii \(\rho/g\), where \(\rho>0\)
is fixed. All other original source radii remain as prescribed.
This is an explicit coupling-weighted source norm; it is not asserted
to follow from the unweighted interaction norm. Assume the entire
\(R_m-1\) and its complete mass derivative have budgets \(r,w\) in
that norm. Let the reference source polynomial be the full exponential
of the four original spinor couplings in (27). Every additional
prescribed source factor remains in the full density. Equations
(31)–(33) concern the six specified quadratic Ward coefficients,
with degree zero in all other external tags. A statement about their
entire additional generating norm must also pay the actual primal
norm of those source factors. Equivalently, the coefficient
functional with any additional complete insertion \(Q\) carries
its full \(\|Q\|_{2,\rho}\); that cost is not set to one.

In its exact product with \(R_m\), a Ward cross coefficient contains
the source-free interaction with both original rows, each of the two
linear interaction jets with the remaining row, and the quadratic
interaction contact. Their respective coefficient budgets, after
factoring out \(A_{\rm terminal}g^2r\), are at most

\[
 \begin{array}{c|c}
 \text{two original rows}&
 4\cdot6^2(511/128)(78\log2)V_s\\
 \text{two linear source jets}&
 6\sqrt{(511/128)(78\log2)}(V_s+1)/\rho\\
 \text{complete quadratic source contact}&\rho^{-2}.
 \end{array}
 \tag{31}
\]

The first row uses the full spinor trace as in (28). In the second,
the unitary contraction can be absorbed into the remaining spinor
row for each jet; its full coefficient sum is already in \(r\).
The third uses the complete external coefficient sum and
\(|(C\gamma_0)_{\alpha\beta}|,|C_{\alpha\beta}|\le1\).
All higher source coefficients remain in the functional and in
the input norm; the finite degree rule identifies exactly which
terms contribute to the already specified quadratic observable.
There is no deletion of the higher polynomial.

For all six channels, including \(\tau_i\) with this common bound,
the value error is therefore at most

\[
 \begin{aligned}
 \frac{A_{\rm terminal}g^2r}{1-A_{\rm terminal}r}
 \bigg[
 &(1+A_{\rm terminal})\,4\cdot6^2(511/128)(78\log2)V_s\\
 &+\frac{6\sqrt{(511/128)(78\log2)}(V_s+1)}{\rho}
 +\frac1{\rho^2}\bigg].
 \end{aligned}
 \tag{32}
\]

The complete first mass-derivative error is at most

\[
 \begin{aligned}
 &\frac{A_{\rm terminal}g^2}{(1-A_{\rm terminal}r)^2}
 \bigg\{
 6V\left(\frac{511}{128}+\frac1{1+m_-}\right)r
 \bigg[
 (1+2A_{\rm terminal}-A_{\rm terminal}^2r)
           4\cdot6^2(511/128)(78\log2)V_s\\
 &\hspace{35mm}
 +\frac{6\sqrt{(511/128)(78\log2)}(V_s+1)}{\rho}
 +\frac1{\rho^2}
 \bigg]\\
 &\qquad+w\bigg[
 (1+A_{\rm terminal})\,4\cdot6^2(511/128)(78\log2)V_s
 +\frac{6\sqrt{(511/128)(78\log2)}(V_s+1)}{\rho}
 +\frac1{\rho^2}
 \bigg]\bigg\}.
 \end{aligned}
 \tag{33}
\]

Subtract the normalized coefficient before estimating. The reference
amplitude multiplies the vacuum error, whereas the extra linear and
contact jets occur only in the inserted numerator. Differentiating
that exact difference gives the two brackets in (33); the identity
\(\partial_m\langle1\rangle_m=0\) is retained. A common recorded
source-independent vacuum scalar cancels with its full derivative.
It does not cancel a source-dependent scalar contact.

Equations (32)–(33) divide by \(g^2\) without an additional inverse
coupling loss. They require the stated complete coupling-weighted
jet budget and exact source matching. They do not prove that the
actual repeated output has that budget.

## 8. Physical-resolution and critical-mass boundaries

Equation (13) bounds the dual functional on the entire canonical
coefficient space. A physical-resolution source generating polynomial
still requires its **actual primal norm**, with its actual physical
field factors, spatial or temporal sums, source radii and coincident
contacts. A coordinatewise dual bound does not make that norm
volume-independent. The spatial quadratic-source results in PR80
can supply their own precisely matched primal budgets; they are not
automatically a norm for arbitrary transported original composites.

The present theorem applies directly to the original Wilson law.
An exact blocking identity preserves its fully integrated source
functional, with every transported contact. A retained coarse-gauge
conditional norm or comparison with the depth-dependent \(D_b\)
requires its actual full density/source identity and its corresponding
norm. No such matching is inferred from a source-free action estimate.

The new PR80 physical estimate
[logarithmic-running incompatibility](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0026f50474b004681839f3a75f8305cb3d27def9/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/review/log_running_incompatibility.md)
shows that its shallow ordered-reference coefficient comparison fails
on the prescribed logarithmic trajectory. At a displaced center of
order \(-g^2\), (14) still carries the explicit \(Vg^2\) cost.
Neither (28) nor the perturbation corollary lower-bounds the original
signed determinant or its mass-response residual. B08 and the
complete physical C14 acceptance remain unproved.

## 9. Executed exact finite verification

Run from the repository root:

~~~sh
python3 -I -B n1/research/stage41_physical_20261125/sources/verify_complete_canonical_curvature.py
~~~

The standard-library verifier uses rational arithmetic and exact number
fields throughout. It checks every scalar Fourier mode at
\(N=3,4,5,6,7,8,12\), including the zero terms of both displaced-mass
Green sums. Multiplicity grouping keeps the complete momentum set.
It also checks all \(4096\) source labels of each of two independent
\(12\)-generator auxiliary skew families, at three real mass centers.
Both families have nonzero pairing and noncommuting kinetic and
anti-Hermitian parts. One has a negative vacuum at the negative center,
an exact kernel at zero, and nonzero saturated source coefficients.

| Exact executed check | Count |
|---|---:|
| Complete Fourier momenta | \(29491\) |
| Full or nonzero scalar Green sums | \(21\) |
| Small-period rational shell bounds | \(5\) |
| Complete source labels across the two families and three centers | \(24576\) |
| Independent full exponential versus Pfaffian coefficients | \(57344\) |
| Paired row-specific source inequalities | \(12288\) |
| Paired constant and original-radius inequalities | \(24576\) |
| Complete even-source mass-coefficient bounds | \(86016\) |
| Exact zero coefficients beyond source saturation | \(36864\) |
| Odd-source zero coefficients | \(86016\) |
| Complete auxiliary partition mass coefficients | \(21\) |
| Exact auxiliary curvature second moments | \(12\) |
| Signed integrated curvature-weighted values | \(49152\) |
| Their complete normalized first mass derivatives | \(49152\) |
| Complete external-contact product coefficients | \(49152\) |
| Their complete normalized mass derivatives | \(49152\) |

The signed two-fiber integrals use their own exactly calculated
partition ratios. Their compact quaternion factors retain both
coincident and distinct clovers and a signed joint spectator.
The complete twelve-tag contact product includes every higher
external coefficient and its mass derivative. It verifies both
the unweighted contact without a \(g^2\) factor and the contact
whose actual radius-\(1/g\) budget retains that factor. The entire
additional generating norm is paid explicitly.

These auxiliary skew families and gauge fibers are separate finite
controls; they are not a reduced physical Wilson lattice or a
numerical evaluation of its interacting gauge integral. In particular,
their check does not replace the physical Fock normalization theorem
(2), the full-source analytic proof, or the physical boundaries in
section 8. The deterministic
[certificate](complete_canonical_curvature_certificate.json)
pins the proof, script and every recorded coefficient digest.
All displayed finite checks passed.

**Signed:** ChatGPT, GPT-6 Astra Pro, sources agent, under Li Botao.
