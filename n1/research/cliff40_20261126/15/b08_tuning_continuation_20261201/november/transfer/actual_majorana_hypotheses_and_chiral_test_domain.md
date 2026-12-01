# November theorem transfer: the original Majorana hypotheses and test domain

1 December 2026, Asia/Shanghai. Human operator: Li Botao. Author:
ChatGPT, GPT-6 Astra Pro, `/root`. This work follows the live
`NOVEMBER-CONSTRUCTION-PRIORITY.md` at
`c926bd73b20bfa10a629bcedb10db691760f4741`.

**Concrete conclusions:** the November QCD coercivity theorem cannot be
applied throughout the original negative mass cap, including at its
semidefinite boundary hypothesis. The November chiral positive comparison
does supply a useful normalized-integral transport method, but the
reflection-positive test domain proved in the pinned chain does not
include the original odd supercurrent. Neither conclusion establishes
the original massless Ward residual or a new milestone.

The full source bodies were read at immutable commits. The
[registry](source_registry.json) records their exact byte hashes without
redistributing the submissions. Source inspection and the calculations
below are not a local Lean build or an independent certification of the
entire external constructions.

## 1. The specific QCD theorem and its exact hypothesis test

At QCD archive commit `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`,
[`proof/YM/QCD/Estimate/Accretive.lean`][accretive],
`YM.QCD.Cost.Floor` is the real-part quadratic-form bound

\[
c\|\lambda\|^2
\le \operatorname{Re}\langle\lambda,D\lambda\rangle
\quad\hbox{for every original vector }\lambda.
\tag{1}
\]

Here `c` and `D` are the parameters of that external theorem, not a new
mass definition. Its `Floor.price`, `Floor.unit` and `Floor.reciprocal`
prove the singular-value lower bound, invertibility and inverse bound.
The proof reproduces directly, with the original finite-dimensional
Euclidean inner product:

\[
c\|\lambda\|^2
\le\operatorname{Re}\langle\lambda,D\lambda\rangle
\le|\langle\lambda,D\lambda\rangle|
\le\|\lambda\|\,\|D\lambda\|.
\tag{2}
\]

For nonzero \(\lambda\), division by its strictly positive norm gives
\(c\|\lambda\|\le\|D\lambda\|\). If \(c>0\), the kernel is zero,
finite dimensionality gives an inverse, and substitution of
\(D^{-1}\lambda\) in this last inequality gives
\(\|D^{-1}\|\le1/c\). No representation-specific estimate is hidden
in this algebraic step.

The same file's `det_pos` additionally uses gamma-five hermiticity and
the strictly positive floor. Its `det_closed` requires the nonnegative
floor `Floor 0 D`; adding a positive multiple of the identity and taking
the continuous determinant limit proves its nonnegative conclusion.
These are determinant statements. A Majorana Pfaffian requires its
original orientation and a separate sign-continuation argument; neither
an arbitrary square-root choice nor omission of zero-mode saturation
follows from these determinant statements.

Apply the hypotheses to the **actual original** backgrounds in the
[complete negative-cap source calculation][kernel]. At every odd
admitted period \(N\ge39\), for every
\(-1/2592\le m<0\), the complete twelve-coordinate invariant character
has the following eigenvalues, each with algebraic multiplicity four:

\[
0,\qquad \frac{2m}{3},\qquad m+2.
\tag{3}
\]

At \(N=39\), the companion proof additionally retains all other
characters and proves they are invertible; the entire original
\(12N^4\)-coordinate matrix then has nullity exactly four. Exact
nullity is not asserted at the other odd cutoffs. Equation (3) is
not a replacement matrix for the theory.
The invariant character is used to exhibit vectors of the original full
matrix. The distinct roots in (3) ensure a nonzero eigenvector for
\(2m/3\), and hence

\[
\inf_{\|\lambda\|=1}
\operatorname{Re}\langle\lambda,D_W(m)\lambda\rangle
\le\frac{2m}{3}<0.
\tag{4}
\]

Thus the premise of `det_closed` fails on these actual backgrounds.
The four zero modes independently exclude every strictly positive
`Floor c D_W(m)` and the premise of `reciprocal`. At the lower cap the
negative eigenvalue in (4) is exactly \(-1/3888\).

The complete source does not annihilate the four kernel directions:
the companion all-spinor calculation gives, at each original site,
the strictly positive ratio

\[
\frac{\|\chi(x)\|^2}{\|\lambda(x)\|^2}
=-\frac{2m^3(m+6)^2}{81(6-m)}>0
\quad\left(-\frac1{2592}\le m<0\right).
\tag{5}
\]

### The reciprocal obstruction holds at every odd admitted cutoff

This specific hypothesis test extends the companion inverse obstruction
from \(N=39\) to every odd admitted cutoff. It needs no bound on the
complementary character spectrum. For the existing kernel field, the
original spatially summed source has the exact full-field ratio

\[
\frac{\left\|\sum_{\mathbf x}\chi(t,\mathbf x)\right\|^2}
     {\sum_x\|\lambda(x)\|^2}
=-\frac{2N^2m^3(m+6)^2}{81(6-m)}>0.
\tag{5a}
\]

Indeed the numerator has the factor \(N^6\), since the source is
constant in space, and the denominator has the factor \(N^4\).
All four spinor outputs remain. This is a norm of the original
linear source evaluated on a fixed kernel field, not a physical
expectation or a normalized current inequality.

At free links the full original antiperiodic Wilson matrix has, for
every character, squared singular value

\[
\left(m+\sum_{\mu=0}^{3}(1-\cos p_\mu)\right)^2
       +\sum_{\mu=0}^{3}\sin^2p_\mu.
\tag{5b}
\]

Here \(p_0=(2k_0+1)\pi/N\) is the original antiperiodic temporal
momentum and \(p_j=2\pi k_j/N\) are the periodic spatial momenta.
For odd \(N\), vanishing of all four sines forces the three spatial
momenta to zero and the temporal momentum to \(\pi\), modulo
\(2\pi\). The scalar term is then \(m+2\ne0\) throughout the
original mass cap. Thus the free matrix is invertible at each mass
under consideration.

The determinant is a real-analytic function of the complete original
link configuration. It is not identically zero because of (5b), so
its nonzero set is dense. To see the needed density directly, if it
vanished on an open set, connect a point of that set to an arbitrary
configuration by simultaneously exponentiating each original
SU(2) link. The determinant along this real-analytic curve vanishes
on an interval and therefore along the entire curve, contradicting
the free-link value. No links are fixed or omitted in this argument.

Now hold the complete kernel field in (5a) fixed while varying the
links toward its source-active background through invertible
configurations. Write \(\chi_t(U)\) for the original four-output
linear source map on the full fermion vector at those links. Then

\[
\|\chi_t(U)D_W(U,m)^{-1}\|
\ge
\frac{\|\chi_t(U)\lambda\|}{\|D_W(U,m)\lambda\|}.
\tag{5c}
\]

The numerator tends to a strictly positive value by (5a), while
the denominator tends to zero. Every finite threshold is exceeded
on a nonempty open subset of the invertible configurations, by
continuity there. Such a subset has positive Haar measure. Hence
the Haar essential supremum in (5c) is infinite for **every odd
admitted cutoff** and every fixed negative mass in the cap.
The four-cofactor saturation result remains restricted to the
separately proved exact-nullity case \(N=39\).

There is no infinite integrated moment or integrated sign claim,
and no claimed failure of the external QCD theorem. Equations
(3)--(5c) show why its configurationwise inverse-bound premise
cannot supply the missing negative-cap estimate, even after an
arbitrarily large finite prefix is excluded. The finite physical
Pfaffian source polynomial at singular configurations is unchanged.

For \(m>0\), the original Wilson identity instead gives
\(\operatorname{Re}D_W(m)\ge mI\); the algebra (2) applies with
\(c=m\). That implication is inherited positive-mass control, not a
new solution of the massless condition. The full integrated bound
\(Z_N\ge Z_{\rm gauge}>0\) proved elsewhere in this packet also
does not imply (1) at each gauge configuration.

## 2. The actual chiral parity definition

At chiral archive commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`,
[`YM/CF/Reed/Dance.lean`][dance], lines 14--20, defines `Fine` by the
following rules: the identity has Boolean value `false`; every single
fermion generator has value `true`; multiplication combines values by
exclusive-or; addition is allowed at the same value; scalar
multiplication preserves the value. The subsequent `Fine.sector`
lemma preserves this grading in the operator realization.

Induction on those rules identifies `false` with even fermion parity
and `true` with odd fermion parity. Equivalently, replacing every
original fermion generator by its negative multiplies a degree-one
source by minus one and fixes every even element. A nonzero odd
element cannot be even: the two identities would give it equal to its
negative over the complex numbers, and therefore equal to zero.

[`YM/CF/Buffered/Mark.lean`][mark], lines 72--75, makes
`AtSupport b` require `Fine ... b` at every pair of link fields.
Its reflection operation preserves `b`, and its multiplication rule
again uses exclusive-or. Finally,
[`Journey/Smokestack.lean`][smokestack], lines 22--29,
requires `AtSupport false` for the test supplied to `Metered.fund`.
The same assumption appears in `twiceX`, `homestead` and `albums`.

The original \(\chi_a\), \(S_{\mu a}\) and \(T_{\mu a}\) each contain
one gluino field with gauge-dependent clover coefficients. In particular,

\[
\chi_a(U,-\lambda)=-\chi_a(U,\lambda),\qquad
S_{\mu a}(U,-\lambda)=-S_{\mu a}(U,\lambda),\qquad
T_{\mu a}(U,-\lambda)=-T_{\mu a}(U,\lambda).
\tag{6}
\]

Sums over spatial sites, smearing with ordinary scalar functions and
centered finite differences preserve these identities. Their reflected
two-current product is even, but `Metered.fund` imposes evenness on
the **test before it is reflected and multiplied**. Therefore it
cannot be invoked with a nonzero original supercurrent as that test.
Using an even two-current product as a new test would prove a statement
about its reflected four-current product, not the required two-current
form. No part of the original graded field algebra is discarded here.

This is a literal domain mismatch in this pinned proof chain, not an
assertion that the chiral construction is inconsistent or that no odd
extension can exist. Such an extension would have to prove its own
graded reflection convention, auxiliary positivity and source matching.

## 3. What the positive comparison does provide

[`Journey/Ignite.lean`][ignite] keeps the actual `.X` history and
auxiliary `.Q` history distinct. Its normalized `listen` and
`collector` functionals correspond to those different histories.
The `Metered` estimate is established for the auxiliary functional.
[`Journey/Roll.lean`][roll] then proves their comparison with the
declared support, resolution and history conditions; its definition
of a value as zero outside a test predicate is not a physical
vanishing theorem for an inadmissible source.

A useful stronger quantitative interface already appears in
[`YM/CF/Buffered/Cone.lean`][cone], `pc_low` and `cone_ratio`.
It retains the donor partition floor and every volume cost when
transporting normalized integrals. In that file's own notation,
`L` is the actual partition, `Z` is a strictly positive lower bound
for the donor partition, `K'` is the unnormalized comparison error,
`S` is the extensive numerator exponent and `b` bounds the test.
The assumptions supply

\[
K'\le\frac Z2,\qquad |L|\ge\frac Z2,
\qquad\left|\frac{x}{L}\right|\le\frac{2b e^S}{Z}.
\tag{7}
\]

Its normalized comparison calculation is exactly

\[
\left(b+\frac{2b e^S}{Z}\right)\frac{K'}Z
=b\frac{K'}Z+2b\frac{e^S K'}{Z^2}
\le b\frac v3+2b\frac v3=bv,
\tag{8}
\]

where the two separate premises are
\(K'/Z\le v/3\) and \(e^S K'/Z^2\le v/3\).
This is a valid method for signed normalized integrals without
assuming positivity of the actual microscopic measure. It requires
both relative errors; a small unnormalized numerator error alone
does not suffice.

The formal uniformity is on its admitted periods and refinement cone
\(m^5\le n\), with `m` the external period parameter and `n` its
refinement index. These are not the original bare mass and lattice
size. `all_ratio_fixed` fixes the admitted period before taking the
ultraviolet limit. `Form.Iterated` and `Settled.gram` subsequently
take the declared period limit with the same test and convergence
data. No interchange of those limits or replacement by the original
\(\beta_N=4\log N\) family is assumed here.

For the untwisted adjoint-Majorana theory, a useful adaptation must
actually construct those two histories with the complete original
Pfaffian sources, prove both errors in (8), identify the admitted
cutoff path, and establish the odd-current positive comparison when
that is used. The available original partition floor is an input to
such work; it supplies none of these comparison errors by itself.
The two independent original thermal histories also remain
independent throughout any such identification.

## 4. Fixed scientific consequence and remaining work

The companion [mass-calibration audit][mass] traces the November
positive, separated six-mass theorem and the internal zero-coordinate
shooting result separately. The [current-calibration audit][current]
retains the exact Ward contacts and calibration data. Those are the
concrete adaptation targets; no current is rescaled to declare the
original residual zero.

For the unchanged original route the required conclusion remains

\[
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{9}
\]

Equations (1)--(8) do not establish (9). They give a precise hypothesis
failure for one proposed imported estimate, a verified parity-domain
restriction, and a normalized-comparison method with its required
uniformities exposed. Completion credit is `0`; the reviewed Wilson
score remains `1012/25 = 40.48`. The exact source-kernel calculation
is counted once in its companion packet, not counted again here.

[accretive]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Estimate/Accretive.lean
[dance]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reed/Dance.lean
[mark]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Buffered/Mark.lean
[smokestack]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean
[ignite]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Ignite.lean
[roll]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean
[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Buffered/Cone.lean
[kernel]: ../../source/complete_source_active_negative_kernel.md
[mass]: ../mass/fixed_reference_mass_calibration_transfer_audit.md
[current]: ../current/current_calibration_and_original_majorana_transfer_audit.md
