# Independent analytic review of the local moments and complete-current bounds

28 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Task `cliff40-15`, Issue 149, PR 166; scientific input
`201720ebb3bd51c92b7aa53740ef96082a27a7e5`.

**Verdict: both proofs are accepted at their stated scope.** The first is
authored by `/root`; the second by `/root/physical_current`, which imports
the first explicitly. This is a distinct internal AI analytic review and
an independent verifier replay, not external human refereeing or formal
verification. I contributed no mathematical argument to either theorem.
My two pre-freeze current-proof suggestions specified that the insertion
count is positive and that the two rotation singular values are
potentially nonzero; these were clarity corrections only.

The reviewed proof bytes are:

| Component | SHA256 |
|---|---|
| `../local_moments/eleven_link_absolute_minor_moments.md` | `c0109be4cfb3633d4e89d817bff9ea1c48820a4fb6607db73d71dfbeb5e37f29` |
| `../physical_current/volume_uniform_current_sources.md` | `7f5b5236a8df750b73eedc4f37c63a468bde5b1bbd44fd462c43db646ad311c6` |

The adjacent `source_bounds_review_snapshot.json` fixes all eight proof,
verifier, certificate and source-registry artifacts, the successful replay
results, and their immutable repository dependencies. I independently
matched all seven registry entries, representing six distinct original
files, to their SHA256, byte count and Git blob in the nontruncated live
input tree. The concurrently supplied moment proof also matches the
current theorem's declared hash.

## 1. The eleven-link absolute-minor supplier

The quaternion degree-four statement is imported from the original
coordinate-minor theorem at its pinned blob. Its scope includes every
coordinate minor through zero modes. It is not inferred from a sample of
minor matrices. Multiplication by the fourth power of the stereographic
denominator gives degree at most eight in each coordinate, so the stated
tensor Legendre reproducing formula applies also to complex-valued
minors. Taking its absolute value supplies an estimate for the original
absolute minor rather than requiring positivity of its polynomial.

The exact one-variable constant is

\[
1+\frac52+\frac{27}{8}+\frac{65}{16}+\frac{595}{128}
=\frac{1995}{128}.
\]

The normalized Haar factor, the seventh power of the stereographic
denominator after combining numerator and measure, and the original
one-link action variation give exactly

\[
e^{-1}\frac4{\pi^2 4^7}
\left(\frac{256r}{1995}\right)^3
=\frac{4096r^3}{e\pi^2 1995^3},
\qquad
r=\left(1+\frac{48\sqrt3}{g^2}\right)^{-1}.
\]

Here the chart radius is the radius already defined in the supplier.
The resulting density bound is valid for each exterior whose absolute
normalizer is nonzero. Exteriors of zero normalizer are null for that
absolute law. Conditioning on fewer links is a conditional mixture of
these laws; therefore the same bound survives, and eleven successive
conditional factors give the eleventh power. This step does not assume
independence of physical links or a positive signed partition function.

The comparison graph retains eight vertices and eleven spatial edges.
Every root has a breadth-first tree of height at most three, with four
chords. Choosing a maximum-norm vertex of a normalized lowest real
eigenvector gives root norm at least \(1/\sqrt8\). The union over its
eight possible locations is necessary and is present. After the fixed
tree gauge change for each such root, all four chords are independent
under product Haar. This change is used only for the Haar estimate;
physical gauge dependence has already been covered by the conditional
density bound.

The movement estimate and spherical-cap estimate give exactly

\[
\sqrt8(\sqrt2+2\sqrt6)=4+8\sqrt3\le18,
\]

\[
8\frac{16}{(18\sqrt\epsilon)^2}
\left[\frac94(18\sqrt\epsilon)^2\right]^4
=\frac{6561}{2}18^6\epsilon^3
\le5184^3\epsilon^3.
\]

The last inequality uses \(5184=16\cdot18^2\) and
\(6561\le8192\). The cap computation is valid when
\(\epsilon\le1/5184\); above this range, the probability bound one
completes the claimed minimum. The root depends on the eigenvector, but
the finite union and deterministic directional net handle that dependence.
No eigenvector coordinate is discarded. Taking the threshold down to zero
also proves that a singular comparison graph has Haar measure zero.

The resulting moments are

\[
\int\lambda_{\min}^{-j}\,dU
\le\frac3{3-j}5184^j,\qquad 0<j<3.
\]

The original full kinetic form dominates the graph form, since all
other physical edge squares are retained and nonnegative. This justifies
the local evaluation inequality for the complete spinor/color field.
The inequality for a sum over insertion graphs follows by convexity;
overlap between those graphs requires no extra assumption. In particular,
the current coefficient is exactly
\(144\cdot5184=746496\), and the two required moments cost the
eleventh, rather than a volume-dependent, power of the displayed
conditional density. Under the declared logarithmic running, its
logarithmic power is exactly \(3\cdot11=33\).

These statements keep the absolute-minor law distinct from the signed
physical expectation. The supplier correctly requires the actual
absolute-to-signed ratio before returning to a negative-mass physical
normalization.

## 2. The volume-uniform geometry and full source determinant

The scalar resistance estimate is valid at every period at least three.
Its centered-shell bound overcounts the last shell at even period, which
preserves the inequality. The shell identity and harmonic-sum estimate
give

\[
\frac{8\lfloor N/2\rfloor^2+12\lfloor N/2\rfloor}{N^2}
\le2+\frac6N\le4.
\]

The norm of the complete covariant field is periodic even at the
antiperiodic temporal seam. Applying the scalar inequality to that norm,
using the reverse triangle inequality on each original link, proves

\[
|\psi(x)|^2\le\frac2{N^4}\|\psi\|^2
+16\langle\psi,K\psi\rangle.
\]

This does not replace a physical antiperiodic field by a periodic field.
For the two lowest real color/site eigenfields, the lower evaluation
bound applies to every real unit combination. It gives the smaller
singular value of their two-column value matrix at least
\(1/(2N^2)\) when \(\lambda_5(K)\le1/(32N^4)\).
Four-spinor multiplicity is retained: the fifth full eigenvalue is the
second color/site eigenvalue.

The four-edge holonomy bound, the two equally sized nonzero rotation
singular values, and the two-dimensional color span then give the stated
plaquette bound. Its large-eigenvalue case follows from the elementary
bound one, so it holds on the entire compact gauge domain. Both center
values are included. Combining all four clover leaves and all six
curvature planes gives the full-field inequality

\[
F^\dagger F\le2304qK+
\min\left\{\frac{288q}{N^4},9216q\lambda_5(K)\right\}I.
\]

The constants are consistent with the original clover and current
normalizations: \(16\cdot144=2304\),
\(2\cdot144=288\), and \(2\cdot4608=9216\).
The fifth and later decreasing eigenvalues of the full kinetic Gram are
therefore bounded by \(2304q+9216q=11520q\). The first four are all
retained and bounded separately. Matrix eigenvalue monotonicity, rather
than any commutation assumption, justifies this step. If the output count
exceeds the physical rank, the remaining factors are one; the same bound
still holds.

The imported full charge/chirality determinant identity applies to the
complete source norm. Multiplying its first four factors and all of its
remaining factors proves the displayed positive-mass estimate. The
coefficient of the second-order mass pole in the displayed bound is
\((288qt)^2(1+11520qt)^{2q-2}/N^8\); the imported
actual kernel-saturating configuration has exact residue
\(4096/(625N^8)\). The auxiliary finite-algebra fixture retains the
negative oriented coefficient, while the theorem uses its absolute value.

Using the first two local inverse moments on the first four factors
gives precisely the linear and quadratic coefficients

\[
2\frac3{3-1}=3,\qquad \frac3{3-2}=3.
\]

The remaining factors cost \((1+11520qt)^{2q-2}\), independent of
volume. No restriction on the insertion count is hidden in the two-moment
argument. At zero mass, compact finite-polynomial continuity and the
positive original thermal partition function justify the limit. No
coefficient is evaluated through a background inverse at its zero mode.

## 3. Signed normalization and all additional sources

The negative-mass argument uses exactly the inherited all-minor domain,
including its finite-period admission inequalities. On its good event,
the original Pfaffian orientation is positive and

\[
K+mI\ge\frac{m+u}{u}K.
\]

The good constant term and the nonconstant absolute-law moments are
normalized separately. Their respective factors are

\[
\frac{1-\eta}{1-2\eta},\qquad\frac1{1-2\eta}.
\]

Every bad-event coefficient uses the original coordinate-minor identity
and the bound for that same minor's absolute law. The full sum in equation
(29) includes the empty coefficient, every even output degree and every
required coordinate minor. Thus its value at zero source radius is
\(1/(1-2\eta)\), as claimed. The signed denominator is never replaced
by an absolute partition or by a reflected kinetic comparison. The
argument applies an inverse only on the good event.

The pure-current interval is the stated

\[
-\frac{g_N^2}{292559545958400}\le m\le0.
\]

There the good-event scale ratio is at most two. For fixed finite source
count, the bad-event factor is an explicit exponential of a negative
constant times \((\log N)^2\), multiplied by finite powers of
\(N\) and \(\log N\). The claimed faster-than-every-fixed-power
decay follows on the admitted running sequence. This is not a uniform
claim for source counts growing without an accompanying estimate.

For additional compatible sources, equations (33) and (34) use the
entire weighted row budget. Factoring the full positive determinant
after its current Gram and comparing the remaining inverse with the
original positive inverse retains every mixed coefficient. The required
moment order is \(2+r/2\), with the strict supplier hypothesis
\(p_L>2+r/2\); it is not silently replaced by the pure-current order
two. The improved one-link density applies to every internal cube link,
so its power \(4(L-1)L^3\) is valid for these original cube moments.
The negative bad-event sum contains all \(4q+r\) output tags and the
full weighted row norm. Physical weights and support sums are explicitly
retained; in particular the current's physical normalization contributes
the displayed \(a^{-7}g^{-2}\) to Gram constants.

## 4. Replay results and corrected development failure

Both frozen verifier commands were independently replayed with
`python3 -I -B ... --check` and returned exit status zero.

| Component | Declared grouped checks | Coverage inside those checks |
|---|---:|---|
| Local moments | 16 | Every graph root; 729 tensor reproduction monomials; 70 quaternion monomials; complete-color coercivity and kernel fixtures |
| Complete current | 17 | Full scalar tori of periods three and four; an actual period-three Wilson field with 972 spinor/color coordinates and its thermal seam; all 24 clover leaves; complete auxiliary source algebras with 256 and 4096 subsets; all 2048 even coordinate-minor subsets in the signed fixture |

The coverage numbers are not additional checks. These two components
therefore have 33 primary checks, with no additional count for review
replays. The auxiliary twelve-variable determinant and signed-minor
fixtures are correctly distinguished from the actual Wilson transport
fixture. Finite fixtures do not establish the arbitrary-period analytic
probability or source theorems by themselves.

The first local-moment `--check` replay exposed a certificate comparison
failure after its sixteen mathematical checks: computed graph tuples
were compared with JSON-decoded lists. Independently canonicalizing the
computed object through JSON made it exactly equal to the stored object.
The author then implemented that canonicalization, regenerated the
certificate, and the final independent `--check` replay passed. The proof
bytes and the mathematical check count did not change. This was a real
reproducibility failure in the first replay, followed by a verified
serialization repair; it is not reported as an initially successful
check. The final verifier and certificate hashes are recorded in the
snapshot.

## 5. Acceptance boundary

These are new actual-model upper bounds, including all the declared
current source coefficients and the original signed normalization on
their stated negative interval. They do not prove a lower bound for the
original mixed Ward determinant on the independently required mass-search
domain. Consequently B08.2.2.2 remains open. As the separate
`gate_and_positivity_audit.md` records, that leaf does not itself require
the critical-root or interacting-trajectory conclusions assigned to
B08.3--B08.5; the missing conditioning conclusion must not be enlarged to
include those later conclusions.

The unchanged C14 criterion asks for the physical-resolution estimate
actually needed for the chosen observables and blocking norm. The new
current theorem retains the physical prefactors explicitly and does not
prove their sufficient control in that norm on the required physical
domain. Its complete finite source control is substantive supporting
evidence, but does not close C14. The unchanged E07 criterion additionally
requires control of the actual differentiated regulator defects,
including coupling factors and growing support sums, and reconstruction,
gauge-action and fermion-minor terms. The two reviewed theorems do not
supply those defect estimates or their required vanishing.

There is no change of criterion, weight, gate status or completion credit.
The inspected score remains \(1008/25=40.32\). Completion of the
existing smallest leaf would contribute \(2/25\) and give
\(202/5=40.40\); the present review does not claim that completion.

Acceptance and source-pin evidence are the unchanged current
[ledger](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/milestones/ledger.json),
the two reviewed proofs and their immutable source registries. The
reviewer wrote only within `continuation40p33/scope/` and made no GitHub
changes.
