# A uniform obstruction to literal staircase transport of Wilson source words

Local independent research for Renko6626, Issue 300, December 3, 2026.
Wilson–Majorana, frozen D06/D10, no scoring claim. Input main
`496b64b7c802cf87e13431a8b22630ea45a352a2`, PR 303
`8f245d4e26a0c61e61194fb3dd8045548a747ab8`, PR 268
`754083e61b016004fcf2ecfa3fafdd1ecddb4b28`. Proof and finite checks
by OpenAI Codex. The result concerns a specific proposed physical mark
transport, the insertion of a coarse fundamental Wilson plaquette by
multiplying fine links along its four prescribed paths. It applies in a
strong gauge coupling, large positive bare mass region.

## The fixed separated tests

Use the isotropic fine lattice of spacing \(h\), ordinary SU(2) gauge
links, the Wilson gauge law with plaquette weights
\(\exp(\beta\sum_p W_p)\), \(W_p=\tfrac12\operatorname{Tr}U_p\), one
adjoint Wilson–Majorana field, AP time and periodic space. Constants
independent of links in the action cancel. The fermion action, onsite
orientation, \(D=dI-K\), \(d=m+4\) and \(\|K\|\le4\) are those of the
[PR 303 thermal proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8f245d4e26a0c61e61194fb3dd8045548a747ab8/n1/research/november_d06_rotation_recovery_20261203/thermal_obstruction.md).

Take a coarse mesh \(a=3h\). The orthogonal matrix
\(R=\operatorname{diag}(1,2\mathbf1\mathbf1^T/3-I_3)\) fixes time and
acts by a spatial half-turn about \((1,1,1)\). Its positive determinant,
\(3R\in M_4(\mathbb Z)\), and \(3R\equiv I\pmod2\) can be checked directly.
In quaternion conventions its Spin(4) lift is \((w,w)\) with
\(w=(i+j+k)/\sqrt3\). The trace marks have even parity and no gluino
indices. Since time is fixed there is no change to the temporal AP character
when comparing this choice of local lifted charts.

Represent the oriented coarse \(01\)-plaquette by the loop \(C\) with two
straight three-link temporal sides and the same three-link spatial path and
its reversed translate. The unrotated path runs to \(3e_1\). For \(R C\)
choose the monotone five-link staircase to
\(3R e_1=-e_1+2e_2+2e_3\), in any one fixed order. Both spatial paths
at the two times must be identical translates. Set
\(O(C)=\tfrac12\operatorname{Tr}U_C\). Consider the full two-mark moment,
the average of \(O(C_x)O(C_y)\) in the original normalized law. In the
second moment comparison insert \(O((RC)_{Rx})O((RC)_{Ry})\) in the
*same* fine law. For every anchor \(x\in3h\mathbb Z^4\), \(Rx\in
h\mathbb Z^4\). The boxes can be taken in one interior lifted chart.

Choose nonnegative \(f,g\in C_c^\infty(\mathbb R^4)\) of unit integral,
supported in two distinct physical time intervals of positive separation,
with both supports and rotated supports admitting interior lifts. For
example use a compact smooth spatial bump and two time translates of a
small positive smooth bump. Smear the unrotated pair by
\(a^8\sum_{x,y\in a\mathbb Z^4}f(x)g(y)\) times its kernel, and rotate
anchors plus marks by the above bijection using exactly the same weights.
For small enough \(h\), each physical pair has disjoint time slabs even
after inclusion of the path supports and the collars below. All physical
periods may be fixed large enough for these charts, or may grow. Assume
at least 200 fine sites on every period and separation of the lifted
anchor times and cyclic images by more than 90 fine steps.

**Claim.** There exist explicit constants \(d_0,\beta_0>0\), independent
of \(h\), the torus and the locations of the two admissible marks, such
that for \(d\ge d_0\) and \(0<\beta\le\beta_0\) the unrotated moment
minus the rotated staircase moment at each pair is at least
\(4^{-18}\beta^{18}/8\). After smearing as above the difference is at least
\(4^{-18}\beta^{18}/16\) for all sufficiently small \(h\). The second
bound fixes the same nonzero \(\beta\) and finite \(d\) at every mesh.

## Center parity and a finite conditional calculation

For either placement let \(E\) be the positive-direction links with both
endpoints in one of the two closed fine-coordinate cubes of radius 40 around
its anchors. Write \(b=8\cdot81^4\), \(H=6b\) and \(r=24b\).
There are at most \(b\) links in \(E\) and at most \(H\) plaquettes touching
them. Condition on all other links. Let \(\mu_0\) be the product Haar law
inside \(E\) reweighted and normalized by the full original Pfaffian for
this exterior configuration. Its existence follows from \(d>4\) and the
actual interpolation \(dI-tK\), whose positive onsite Pfaffian sign
persists for every gauge field. There is no replacement of a signed law.
For \(S_E=\sum_{p:\partial p\cap E\ne\varnothing}W_p\), the conditional
two-mark value is
\[
  \frac{\int O(C_x)O(C_y)e^{\beta S_E}\,d\mu_0}
       {\int e^{\beta S_E}\,d\mu_0},\qquad |S_E|\le H .
\]
The denominator lies between \(e^{-\beta H}\) and \(e^{\beta H}\).

Each individual link may be negated without changing the adjoint hopping
matrix or the AP seam. Product Haar measure has the same invariance.
For a term of degree \(n\) in the numerator Taylor series, retain the
plaquettes occurring an odd number of times as a mod-two cubical chain
\(P\). The integral is zero unless \(\partial P=C_x+C_y\) on all
integrated links. Each edge-connected component of \(P\) meeting a loop
edge is contained in \(E\) with its boundary links whenever \(n\le30\).
Indeed the loops lie within three coordinate steps of their anchors in
the sup norm, and a connected chain of \(n\) plaquettes can reach at most
\(n+1\) further coordinate steps. Components whose boundaries meet neither
mark can be discarded. After retaining the components incident to a
marked edge the chain \(P'\) has full boundary \(C_x+C_y\).
All its boundary links are integrated, and any other component sharing
such a link would belong to the same edge-connected component.

Project \(P'\) onto each of the periodic \((0,i)\) coordinate planes over
\(\mathbb F_2\). Coordinate projection commutes with cellular boundary,
with degenerate cells mapped to zero. The projected loop is the boundary
of a rectangle of time height 3 and width equal to the absolute net
\(i\)-displacement of the spatial path. A monotone path gives this directly.
The two time intervals are disjoint. In a two-dimensional square torus the
only mod-two two-cycle besides zero is the full torus, since each adjacent
face pair meets across an edge. The complementary filling exceeds 30
faces by the period hypothesis. Therefore for a chain of size at most 30,
the projected filling must be *exactly* these two rectangles in each
nonempty projection. Each surviving face contributes to at most one
\((0,i)\) plane, so the size is at least 18 in the aligned case and 30 in
the tilted case, from \(2\cdot3(1+2+2)\).

At order 18 in the aligned case, every insertion must occur exactly once
and every face must have orientation \(01\). In each transverse layer
\((x_2,x_3)\) the small-support filling is unique by the same torus argument.
Hence the only chain is the two flat \(3\times3\) disks, also when both
lie in the same transverse layer. The \(18!\) orderings cancel the Taylor
factorial. For Haar measure the remaining integral of the two loop traces
and the 18 normalized plaquette traces is \(k=4^{-18}\). For one disk orient
the exterior loop opposite to its tiled faces, permissible since SU(2)
fundamental traces are real. Every edge integral of two opposite
fundamental matrices contributes \(1/2\) via Schur orthogonality. The
vertex index sums contribute \(2^V\); the normalized trace factors
contribute \(2^{-(F+1)}\). For one disk \(V-E'+F=1\), so the factor is
\(2^{V-E'-(F+1)}=4^{-F}\). The two disks have disjoint edges.

## Uniform estimates in the original law

For two fillings of the same exterior, \(\operatorname{rank}(K-K')\le r\):
every changed hopping term has rows on at most two twelve-dimensional
site fibers. For \(\rho=4/d<1\), the convergent trace-log for
\(\operatorname{Pf}(CD)\) gives
\[
 \left|\log\frac{\operatorname{Pf}(CD)}{\operatorname{Pf}(CD')}\right|
 \le r\frac{\rho}{1-\rho}=:\delta .
\]
Indeed in \((K/d)^n-(K'/d)^n\) there are \(n\) telescoping terms of rank
at most \(r\) and norm at most \(2\rho^n\). Take traces and include the
factor \(1/(2n)\) for the Pfaffian. Consequently the conditional normalized
\(\mu_0\) density relative to product Haar lies in
\([e^{-\delta},e^\delta]\). The degree-18 coefficient of the aligned
numerator is at least \(k-(e^\delta-1)\), since each normalized trace has
modulus at most one.

For example, choose
\[
 d_0=4+16r/k,\qquad
 \beta_0=\min\{1/(2H),\;k\,19!/(64H^{19})\}.
\]
Then \(\delta=4r/(d-4)\le k/4\), whence \(e^\delta-1\le k/2\).
For either orientation the absolute tail of the conditional *numerator*
past degree 18 is at most
\(e^{\beta H}(\beta H)^{19}/19!\le k\beta^{18}/32\).
The tilted numerator has all coefficients through degree 29 equal to
zero, so the same tail estimate applies to its whole value. The
conditional aligned value is at least \(15k\beta^{18}/64\), and the
magnitude of the tilted conditional value is at most \(k\beta^{18}/16\),
using \(e^{\beta H}<2\). These bounds are individually uniform in the
exterior fields; averaging them under their respective actual exterior
marginals proves the claimed lower bound for their difference. The
nonnegative profile sums with weight \(a^8\) converge to one by Riemann
summation, completing the fixed-test assertion.

## Two independently initialized cutoffs

Keep the same physical torus, support guards and positive profiles.
At spacing \(a=3h\), take a **separately initialized** original
Wilson–Majorana regulator with the same bare \((\beta,d)\), and insert
the pair of its *elementary* \(01\)-plaquette traces at \(x,y\).
At \(h\) insert the rotated coarse word using the five-link spatial
staircase already specified. Each reading has its own original signed
partition function. The conditional proof applies to each independently.
At the coarse cutoff choose the same radius-40 construction in *coarse*
steps, and assume the physical window is large enough for the guards in
coarse units as well. This is automatic eventually for fixed physical
time separation and periods.

In the coarse calculation the minimal two-sheet support has exactly
two faces, one per mark. At order two the unique term contains both
distinct plaquettes, giving Haar coefficient \(k_2=4^{-2}=1/16\), since
each squared elementary normalized trace has Haar integral \(1/4\).
At the fine cutoff the staircase calculation has zero coefficients
through order 29. Put
\[
 d_1=4+16r/k_2,\qquad
 \beta_1=\min\{1/(2H),\;k_2\,3!/(64H^3)\}.
\]
For \(d\ge d_1\) and \(0<\beta\le\beta_1\), the coarse conditional
numerator has degree-two coefficient at least \(k_2/2\), while the
fine conditional numerator starts at higher order. The uniform tail
past degree two is \(e^{\beta H}(\beta H)^3/3!\le k_2\beta^2/32\)
on either graph. The conditional denominators on the two graphs each
lie in \([e^{-\beta H},e^{\beta H}]\), so the same inequalities as
above show that the *independently normalized* coarse minus fine
reading is at least \(k_2\beta^2/8=\beta^2/128\) per anchor pair, and
at least \(\beta^2/256\) after the fixed separated smearing for all
sufficiently small \(h\). This corollary also holds for the aligned
straight-side embedding at the fine cutoff, whose first allowed degree
is 18. It exhibits an obstruction even before attempting a rotation.
The equal-bare-parameter convention in this corollary is part of the
tested rule. Independently calibrated or induced actions are different
rules; applying either of them quantitatively to the physical source
roster requires its own comparison.

## Interpretation for the proposed refinement

The two bare oriented plaquette insertions are actual compact, even
gauge-invariant words measured on an original normalized fine Wilson–
Majorana law; the separation and smooth weights are fixed in physical
units. The comparison fails solely for the rule specifying side paths
above. Comparing an independently initialized coarse law to either
image requires more input. The coefficient includes the disconnected
vacuum part. A local identity counterterm can affect even a separated
two-mark moment. Normalizations for curvature or tensor fields, their
mixing, and whether the chosen path representative approximates a
calibrated source on the critical trajectory are additional questions.
These bare masses and gauge couplings lie away from the proposed
massless weak-coupling limit. A finite- or infinite-volume cubic gluino
source still requires its own ordered spin action and mixing. This
result rules out an exact or parameter-uniform vanishing-error claim
for naive staircase transport on a parameter family containing this
strong-coupling heavy regime. It does not rule out the intended tuned
comparison for separated physical distributions.
