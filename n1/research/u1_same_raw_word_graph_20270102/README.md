# U11: same raw OS word closure with weak generator registration

Human operator: Li Botao. AI: OpenAI ChatGPT agent; no distinct-family acceptance is claimed.
[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, adjoint-overlap route, U1.U11.
Input main: `45ce40323324dbb3897467e97e394b13cbe824d3`. First missing supplier: actual normalized weak Ward and graph-domain registration on the selected interacting carrier.

**Scope.** Conditional connector on the original selected OS Hilbert space. It uses
the same word read, adjoint and Ward witnesses as the existing raw-flux
construction. The interacting microscopic suppliers, the selected physical
sector, and its raw Ward limits are not supplied here. This is not an
unconditional U11 or mass-gap theorem. No grading change.

## A redundant generator hypothesis can be removed

The earlier [Sprint12 joint graph](../mass_gap_supercharge_domains_and_uniform_sectors_20261229/12/README.md)
explains how to use the original raw-flux packet, but its replay does not
import that packet. Its connection instructions require the actual strong
four-generator derivative on the raw word images. For the graph closure
only the time generator is required. The strong time derivative does
not need to be independently registered.

Let $L:V\to D^\infty(T)$ be the original raw word map, and $p_0$
its recorded physical time derivative. The same given joint spectrum
 $T$ supplies a densely defined energy generator $H$ on $D^\infty(T)$.
Its actual time orbit satisfies

\[
\left.\frac{d}{dt}T.U(te_0)Lw\right|_{t=0}=iHLw.
\]

The raw-flux constructor already requires, for every pair of words
$u,w$,

\[
\left.\frac{d}{dt}\langle Lu,T.U(te_0)Lw\rangle\right|_{t=0}
=i\langle Lu,Lp_0w\rangle.
\]

Here the inner product is linear in its second argument, as in the
original Lean code. Uniqueness of the derivative and cancellation of the
nonzero scalar $i$ imply
\(\langle Lu,(H L-Lp_0)w\rangle=0\) for all $u$.
The given density of $L(V)$ forces $HLw=Lp_0w$. Consequently the strong
time read is exactly $iLp_0w$, without an independent derivative
premise. These are precisely the existing
`actualEnergyTranslationDerivative` and `originalU11RawEnergyWeakRead851`
theorems. The lower frame has unchanged time momentum. On every word
image, equality with the original energy generator proves equality of
the bounded cut reads against the exact momentum symbol. The existing
raw $p_0$ graph regularity and order-two graph density extend this
bounded read identity to the smooth domain: pick graph order
`max k 2` where $k$ bounds $p_2(p_0\cdot)$, then the two continuous
cut maps converge along the same approximating sequence. This gives
`IsTranslationGenerator T 0` for the same lower-frame superalgebra with
no independent strong witness, and avoids importing the tagged-operator
catalogue merely to construct its time generator.
This reasoning uses neither a gap nor a positive lower bound on nonzero
energy.

## Register the charge outputs before taking the graph closure

Write $q_0,q_1,b_0,b_1$ for the original chiral and reflected raw word
maps, with the original normalization. In the fixed lower frame the
raw maps must be

\[
q^{\mathrm{low}}=(b_1,-b_0),\qquad
b^{\mathrm{low}}=(q_1,-q_0).
\]

This is the same epsilon conjugation and chirality swap as
`originalLowerPauli851`; it is not just a change in the sign of spatial
momentum. Define the four output maps
\(r_{i,0}=q_i^{\mathrm{low}}+b_i^{\mathrm{low}}\) and
\(r_{i,1}=i(q_i^{\mathrm{low}}-b_i^{\mathrm{low}})\).
The exact raw read lemmas identify each $L r_{i,b}w$ with the real
charge $R_{i,b}Lw$, as vectors on the same Hilbert space. The joint
graph is therefore the closure of the explicit raw column

\[
\mathcal G=\overline{\{(Lw,(Lr_{i,b}w)_{i,b}):w\in V\}}.
\]

No inverse to $L$, no injectivity of a word representation, and no
independently chosen closed charge is used. The graph-density theorem
already gives a sequence approximating any smooth vector in the
second band seminorm. The four charge images converge along that
*single* sequence, by the four simultaneous bounds in Sprint12
`wordChargeBound`. Thus `wordGraph` applies literally. Its polarized
identity on the joint form domain gives

\[
\sum_{i,b}\langle R_{i,b}x,R_{i,b}y\rangle
=8\langle H^{1/2}x,H^{1/2}y\rangle.
\]

The coefficient 8 is the original unhalved real-basis convention: each
of the two real combinations for fixed spin index contributes twice the
sum of chiral and reflected squares, and the mixed trace is $4H$.
The same graph's joint zero set is precisely the range of $T.\mathrm{cut}(0)$,
not merely a nonzero-energy cutoff subspace. The complex adjoints and
self-adjoint real closures remain those of Sprint12, with the literal
raw outputs.

## Verification boundaries

The analytic raw-flux/Sprint12 connector above is not a fresh Lean kernel replay
of their union: the historical packages use Lean 4.19 and the complete
compatible library was not available in the current environment. No new
declaration from that connector is shipped as if checked. The distinct
[finite-grid derivative theorem](Discrete/Taylor.lean) below is checked
in Lean 4.32; see [replay](REPLAY.md). It only verifies the stated
mathematical transfer and not the actual interacting lattice bounds.
Existing upstream receipts retain their original scopes. The U11
grade-1 criterion remains open because the constructed original
selected interacting trajectory and Ward suppliers on it are required.

## All four generators from weak spectator derivatives (analytic extension)

The same argument extends to the spatial components without a new
strong differentiability assumption, not merely to time. Suppose that
the original common raw word register supplies the weak Ward derivative
for each component $j$, with the existing lower-coordinate sign in
spatial directions. Write $G_j^{\rm raw}w=p_0w$ for $j=0$ and
$G_j^{\rm raw}w=-p_jw$ otherwise. Then at each $w$,

\[
\left.\frac{d}{dt}\langle Lu,T.U(te_j)Lw\rangle\right|_{t=0}
=i\langle Lu,L G_j^{\rm raw}w\rangle
\]

for all raw spectators $u$. Since $Lw\in D^\infty(T)\subset D(H)$,
the actual joint spectral measure of $T$, supported on the closed
forward cone, has finite energy-square moment on $Lw$. On its support
$|p_j|\le E$, so for real nonzero $t$,

\[
\left|\frac{e^{itp_j}-1}{t}\right|\le |p_j|\le E.
\]

The difference quotients converge in the Hilbert norm by dominated
convergence: the square of the difference from the limiting symbol
$ip_j$ is bounded by $4E^2$. This proves the strong derivative
$i\int p_j\,dT(p)Lw$, where the integral is well defined on the
energy domain. It involves the actual joint spectrum, not a separate
translation representation. Spectator density and the weak Ward
identity now identify the derivative vector with $iLG_j^{\rm raw}w$.
Applying any bounded energy cut yields the corresponding clipped
momentum symbol on every original word image. The order-two
approximation commutes with both sides via the original $p_j$ graph
bound and continuity of the bounded cut maps, exactly as in the time
proof. Thus all four generator registrations on the same smooth domain
follow from weak raw reads. This derivation uses no division by a
positive lower spectral threshold; zero energy and possible gapless
continuous spectrum are included.

This last extension is a mathematical proof and proposed Lean
simplification, not a new checked formal module. The weak spectator
derivatives themselves remain actual physical obligations.

## Finite-spacing weak derivative transfer on the original word moment

The weak source in the preceding statements can be reduced to a
finite-spacing condition without assuming continuous-time or continuous
spatial translations on an individual lattice. Fix an ordered pair of
original raw words and the corrected normalization. Along the same
admitted cutoff/period trajectory, let $a_n\downarrow0$ be the physical
spacing and $F_n(k)$ the normalized spectator/translated-word
correlator at displacement $k a_n e_j$. No replacement ensemble or
spectral gap is used.

Assume the actual moment limits define $F(t)$ for grid sequences
$k_n a_n\to t$ on an interval about zero. Assume the actual normalized
first difference
$d_n=(F_n(1)-F_n(0))/a_n$ converges to the physical Ward reading $d$.
If the same source family gives a uniform second difference estimate
\[
 |F_n(k+1)-2F_n(k)+F_n(k-1)|\le C a_n^2
\]
for every grid triple in the interval, then $F'(0)=d$.
Indeed, setting $D_n(k)=(F_n(k+1)-F_n(k))/a_n$, the estimate says
$|D_n(k)-D_n(k-1)|\le C a_n$. For positive $k$, the telescoping
sum gives
\[
 |F_n(k)-F_n(0)-k a_n d_n|
 \le C a_n^2 k(k-1)/2.
\]
For $k<0$, the backward telescoping sum gives instead
\(C a_n^2 |k|(|k|+1)/2\). Taking $k_n a_n\to t$ yields
$|F(t)-F(0)-td|\le C t^2/2$. Dividing by $t\ne0$, then taking
$t\to0$, proves the claimed derivative in either direction. The proof
requires neither commutation of a derivative with an undefined limit nor
uniform differentiability for finite lattice interpolation.

For U11 this singles out a finite test that can be supplied by an
actual two-discrete-translation energy bound with the two literal
spectator/source labels and their common Ward normalization. It does
not replace that bound by a smooth-reference assertion. First difference,
second difference, and the moment limit must concern the *same*
normalized trajectory, with the same reflected and physical source
fields. The corrected Generation/Expansion/Energy source must still
supply these three ingredients. This conditional transfer is useful
because the underlying lattice has only discrete translations, and
no continuum strong derivative has to be assumed in advance.

### Native source and the Euclidean-time distinction

The actual source hierarchy uses fixed stencil coefficients against
derivatives of smooth compact profiles, as described in
[Higher energy, Lemma 1](../overlap_adjoint_20261205/overlap_higher_energy_dec26.md).
It applies the finite-cutoff bounds with separated supports and a
positive minimum separation, including the fixed centering. On such a
raw spectator/word pair, shift *all* profiles of the translated word by
$f(x)\mapsto f(x-t e_j)$. A shift on a lattice displacement agrees
with the original translated field, including spin transport on a seam.
This profile definition also makes sense for non-grid real parameters;
it is not a continuous microscopic translation symmetry. Differentiating
twice differentiates the profiles, not the finite lattice fields:
the terms are the sum of single second derivatives and twice the sum
of distinct first-derivative pairs. The source is multilinear in each
profile. Thus a uniform normalized separated-word bound for this
profile list, with two extra derivatives and the original lower-field
and scalar centering, implies the required uniform second-difference
estimate by the ordinary integral Taylor estimate. The first derivative
at zero is the negative profile derivative on each translated field
and has the exact same normalized source registration. Convergence of
the corresponding finite profile moments gives the claimed first
difference limit, with error at most $Ca_n/2$. This is conditional on
the actual uniform bound surviving the corrected integrated history,
not on a free or reference law.

The time coordinate at finite spacing is **Euclidean**. In
[Forward Cone, equation (5)](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md)
the actual word shift obeys
([T_t E]=e^{-tH}[E]\) for positive Euclidean time, so a positive
time-grid first difference is the weak reading of (-H\), not
(iH\). The corresponding Minkowski time derivative is (iH\)
only after the same OS semigroup has been identified with the actual
spectral (H\); this is where spectral calculus on (D(H)\) applies.
Spatially ([T_{\mathbf x}E]=e^{-i\mathbf x\cdot\mathbf P_{\rm primary}}[E]\),
therefore the real-coordinate lower spatial momentum is
(-P_{{\rm primary},k}\). Do not reverse these signs or treat the
Euclidean time difference as a real-time lattice orbit.

The cone itself is obtained in Forward Cone from the thin-word SUSY
algebra before its all-word extension. Our spectral dominated
convergence argument is strictly downstream of that cone on the
same carrier; it cannot prove or bootstrap the cone. It also does
not replace the closed-graph self-adjointness theorem for real
charges with a statement only on the common smooth domain.

### Literal centered derivative source and ordered limits

The native prescription is stronger than a generic differentiability
assumption. At the input commit the derivative note is blob
`fbdcb76d2c635202ced943ba9b9ca62f88abf29e`, the collisions note is
`6beabf2969ffbce3f02c11ff3830ccfe1aa00783`, Higher energy is
`f8490c1abc22a1e9a8aaee643c0ce6dfb6d84128`, and Forward Cone is
`d62c681a43badce702f3eccd0bf1cf00f0b3b70a`. The corrected common
construction is blob `f4c6868fda361b805cab61806b62eb8b0d81d640`. [Total derivatives, §4 equation (8)](../overlap_adjoint_20261205/overlap_schedule_derivatives_dec26.md)
registers every derivative label as the same complement label with the
signed derivative of its profile, including every contact of that
label, before diagonal restriction. Hence for a group of translated
fields the derivative of the finite profile expression is the original
sum of total-derivative field insertions. There is no additional
independent fitted derivative field. For
\(\overline O(v;f)=O(v;f)-\omega(O(v;f))1\), the same identity holds
*with the subtraction retained*, by linearity of the fixed functional.
In particular, one need not set the derivative of an individual
finite-cutoff scalar to zero.

Write $m$ for the number of moving profile slots. For a fixed ordered
spectator and moving word, after decomposing derivative labels by (8),
let $M_i$ be the maximum over the needed zeroth, first and second
directional derivatives of the corresponding profile's $C^6$ norm;
for a stationary slot only its original $C^6$ norm is needed.
These profiles retain their supports. A fixed sufficiently small
translation interval preserves the minimum separation and the
reflection-plane margin. Every second derivative of the moving-word
moment is the sum of (m) same-slot second-derivative terms and
(m(m-1)\) ordered distinct-slot derivative terms. There is no extra
Grassmann sign from the even translation derivative: the canonical
word ordering does not change. Thus a bound
(B\prod_i\|f_i\|_{C^6}\) for the actual normalized multilinear
correlator controls its second translation derivative by the explicit
constant (m^2 B\prod_iM_i\). Finite linear combinations of
derivative-compatible labels use the sum of these bounds. For
higher-dimensional labels this requires the corresponding corrected
high-field bound, not just the result for dimension at most five.

There are **two ordered applications**, not a new diagonal cutoff/period
trajectory. [Collisions, Theorem 2 and Proposition 3](../overlap_adjoint_20261205/overlap_composite_collisions_dec25.md)
give the declared fixed-period normalized density and separated-word
bounds and the same selected cutoff limit, with constants permitted to
depend on that fixed period. Once the corrected same-law finite
suppliers justify those hypotheses, the finite-grid theorem applies at
each fixed period, with that period's constant. The difference at a
small spacing between the first grid difference and the exact
profile-derivative insertion is at most half the second derivative
bound times the spacing. Thus convergence of the derivative-profile
moment in the fixed-period hierarchy proves convergence of the first
difference to the same Ward reading. No uniform finite-cutoff estimate
in the period is needed at this step.

At the second step, [Collisions, Theorem 3 equation (13)](../overlap_adjoint_20261205/overlap_composite_collisions_dec25.md#6-the-reflected-form-and-the-cell-sum)
has a period-independent (C^6) bound **at the cutoff limit**,
including the actual auxiliary normalization and prescribed separation.
This yields a period-independent quadratic Taylor bound for the same
profile families. Along the already selected period subsequence,
the derivative-profile moments converge by the same normalized
hierarchy. The theorem `ordered_period_derivative` passes that
quadratic inequality to the physical volume limit and obtains the weak
derivative there. Therefore the original weak registration follows
once the exact corrected cutoff and period source estimates are supplied,
without assuming a separate joint finite-cutoff uniformity, and without
reordering limits or changing the common history.

This is a source-level conditional discharge of the independent
U11 weak translation premise. It does not independently establish the
corrected interacting hypotheses of Collisions (13), all-weight
Generation, the original zero-energy selected sector, or its global
Ward limits. Those remain upstream physical inputs.

## Strong derivative from the two-variable reflected Gram, before any cone argument

There is also a cone-independent way to establish the differentiable
raw word graph required upstream of the charge closure. On a fixed
common positive-time word domain, let F(t) be the Hilbert vector of a
real displacement of the word, and set G(s,t) = ⟨F(s), F(t)⟩, with
the inner product complex-linear in its second argument. Both s and
t are real. Use a neighborhood in which the reflected and original
supports remain separated. If G has its first s derivative and then
the mixed t derivative B(s,t) throughout that neighborhood, and
B(s,t) tends to c at (0,0), the two real mean-value inequalities give

    |G(s,t)-G(s,0)-G(0,t)+G(0,0)-s t c| ≤ ε |s| |t|

for sufficiently small s and t. Dividing by nonzero real s,t
identifies this difference quotient with the complex inner product
of the Hilbert difference quotients D_s and D_t. Thus
⟨D_s,D_t⟩ tends to c on the independent two-variable punctured limit.
On the diagonal, ‖D_s‖² tends to Re(c). The polarization identity for
‖D_s-D_t‖² then gives the Cauchy criterion for a limit in the complete
Hilbert space; the strong real derivative of F exists. This uses the
actual full complex Gram, not merely its real-valued diagonal.

[Discrete/Gram.lean](Discrete/Gram.lean) implements the two real
mean-value bounds, the quotient identity, and the strong Hilbert
derivative construction. This supplies the missing functional-analytic
justification in the ForwardCone Eq. (5) argument only when the
actual reflected Gram has the required common mixed differentiability
and the same-domain support property. On literal raw profiles the
input is the derivative-compatible separated-bar and contact
coefficients in the common corrected history, not an independently
fitted surrogate moment. A C² Gram on the common rectangle gives
the stated neighborhood hypothesis. The result does not deduce that
regularity for the actual interacting family; it cannot replace the
physical uniform source expansion. No use of a spectral cone or of
a lower bound on the Hamiltonian spectrum is made in this derivative
criterion; the Euclidean time sign is still -H on the reconstructed
domain. The later cone-dependent DCT argument in the preceding
sections is an alternative downstream result, not a proof of its own
cone hypothesis.
