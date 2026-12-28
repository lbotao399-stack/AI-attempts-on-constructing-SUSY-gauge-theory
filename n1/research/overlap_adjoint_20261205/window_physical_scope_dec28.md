# Scientific scope review of the physical overlap two-point limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, route `adjoint_overlap`, D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/xugap_review, distinct same-family internal AI
scope reviewer, 28 December 2026 UTC.

ACCEPT 2947ddc284c968fcac25f5bdc8f4622e4ec9a10c

**Decision.** I support default complete, grade 1, on D01.2 for the stated
common massless trajectory, selected periods and delayed prescription.
The decision assumes the cited analytic hierarchy, including the November
manuscript at `6ca21d98b4022263fd7f2a3de5b5913b8495ee02`, PDF
`693327be07b624cd7c98344da10f6c6bab533fbb`. I did not independently
reprove that hierarchy. This is an internal mathematical scope judgment.
It supplies no ledger edit, new D01.1 credit, independent parent award,
decision on another gate, external human refereeing or formal verification.

**Contribution disclosure.** In an earlier criterion preflight I suggested
expansion along a positive-height argument with the other slots retained,
a complementary-pair square estimate, and testing the existing delayed
physical start on one diagonal as an alternative to a direct estimate at
microscopic birth. I raised the potential gap between the two schedules.
The author developed the proof and wrote the notes. My assessment here
checks their actual arguments and the frozen scope. The technical reviews
by /root/contact_review are separately attributed.

## 1. Inputs and standard of review

The reviewed commit has tree `03b578bcedae9d7588076eb585fc06d71b789666`.
The directory `n1/research/overlap_adjoint_20261205/` has tree
`0ab2b4af3637757144b5b0b527ce7004a57b9384`. Names in the following table
denote `overlap_window_<name>_dec28.md` in that directory.

| Note | Git blob |
|---|---|
| rows | `b11e4cf115877af6003019e9922ba34fba8ebaf1` |
| tangent | `50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228` |
| isometry | `e5e39506ee4c2425cce3bf2e9c3134696f238e59` |
| residue | `e08b59dfaa21e4ccb333578842df85f11ac1c89e` |
| odd | `bece035261b49dfe6869f1fc7a34ea21c4510a37` |
| return | `f1d7825d4e8fa289f9b020d3557fb16fbfb5080a` |
| product | `4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264` |
| joined | `3d2c3a4e01ddec1c6dc19bc15b65e5a335cc0e6b` |
| gain | `b22d6216e7af67f689ecfa384c6203fe47a5f08b` |
| interval | `813d57fed03586e065210e45446d9dc5c73369c2` |
| probe | `90621c1d3cae139592526bc8cb0ccfd48105dca5` |
| measured | `c0cbf87df7ad44c92be9fb75138ccce1c4e0abba` |
| edges | `075f21161c9518960b90aede9aac5b3ad52c527c` |
| contacts | `4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a` |
| diagonal | `d8adad42298f4da48c52a905b464f65924775871` |
| physical | `3dabc0bb7b975fbe47e36ae078568bd1b378174c` |

I checked 98 distinct local Markdown target and hash pairs in the proof
notes using `git show` and `git ls-tree`. I used the signed
`window_{polar,product,joined,interval}_review_dec28.md` reviews in this
tree and read the later `window_edges_review_dec28.md`, blob
`1d3a7930cb06a6ae5d5d91c59ed19e80d35ede88` at
`c4925f5f1120c90d9e0a82d126aee502ba96d09b`, on the same proof blobs.
For Interval's Bands citation I use §§1–4 as clarified in Cuts §1.
The receipt covers the proof at the stated commit independently of
any subsequent technical review of Diagonal and Physical.
I use the reference-ket correction in `overlap_occupied_words_erratum_dec28.md`,
`53e2e6e1f8998d8885494506148a3c045ac32ca4`.

I compared the parent at `f28f8c2330bbc645c7caf64e675ca1ac15dad94a`,
the division in `n1/milestones/spectral_sources_1_11.md` §§1–2, 4 and
its scope review §3, the four-seam transfer in `overlap_spin_scope_1_12.md`,
and map 1.35.0. At the proof commit the ledger is
`a153a8402ec12376b1d7a91bffa40a8e2e0154c2`, the catalog is
`b007dc5e95d9b7c18fc324723ae16345f685c1ff` and the obstruction register is
`4e008553e54a4c08b4bd954c8d611ed60b26c4ab`. The full D01.2 acceptance
in the catalog reads

> 1. For the specified renormalized gauge-invariant two-point family at fixed physical separation and volume, prove convergence as the physical spacing tends to zero under the actual common mass/coupling trajectory.
> 2. Control the full low-energy contribution as the physical window shrinks; combine it with the existing high-energy tail only after both limits are justified.
> 3. Keep the exact contact prescription and all retained physical test rows. Convergence of free cell spectral traces or smooth sampled backgrounds is insufficient.
> 4. D01.2 retains convergence for the full renormalized physical two-point family with the original low and high energy requirements, separations, volume, contacts and test rows on the actual common trajectory.

D01.1 is the dependency of this leaf. The parent lists B09, C14,
C17 and C18. I used the route-specific normalization, source and
induction hypotheses as cited, without reassessing those grades.
The source-weighted fine resolution in
`n1/physical_gluino_block.md` §§4–5 and the infrared and resolvent
reductions in `n1/infrared_gluino_sources.md` §3 and
`n1/physical_dirac_resolvent.md` §2 explain the distinction between
existence of the low limit and sufficient positive inverse-moment
criteria. A surviving low limit is allowed. The adjoint route uses its
own half-overlap contact and signs.

## 2. Common trajectory and physical family

Physical (1) and Diagonal §§2–3 use the original target and the
single fitted sequence of `overlap_antiperiodic_common_dec25.md` §1.
The selection of the target and period exponents in
`overlap_full_action_selection_dec26.md` precedes the new refinements.
The increasing schedule has identical microscopic spacing and bare
coupling by `overlap_schedule_common_dec26.md` (1)–(4). The fermion is
one adjoint SU(2) Majorana with positive-exponent orientation, zero bare
mass, all four spin signs antiperiodic, periodic links, zero angle and
trivial imposed center. The smooth plaquette collar and Wilson factor,
every admitted component and the original vacuum divisor remain in use.
The torus has equal sides at each selected fixed period. The onset can
depend on the period.

I specifically checked the following potential loss of scope.
`overlap_joint_schedule_limits_dec26.md` §§1–2, 4–5 already specifies
one retained start on **every** sublist. It expressly permits further
errors vanishing at each fixed start. The delayed observable is an
actual insertion on the original measure. Products (11) bounds its
physical support enlargement by a constant times the starting spacing
times its cover radius, tending to zero. Its uncut physical marginal
has the microscopic physical limit by Sewing (2) and Fixed limit §4.
See also `overlap_schedule_review_claude_dec26.md` §3 and
`overlap_schedule_reconstruction_dec27.md` §1. The proof resolves the
original fine matrix on those very insertions. Equality of uncut limits
alone could not transfer a spectral cut. The fixed-order auxiliary
columns are never identified with those of the increasing scheme.

The two observables can each contain several slots. Physical §§2–3
keeps the invariant curvature and spinor polynomials at every fixed
weight, covariant and total derivatives, reference factors, multiple
insertions, Taylor subtractions, diagonal terms and the microscopic
translation scalar. Products (2), (8), (12) bound this construction at
fixed start before the choice of its onset. Distinct separated groups
have the ordered product by Products §5. Joint compact smooth tests
include fixed separated supports and coincident arguments. The statement
concerns distributions, without assigning a point value to a general
distribution.

I checked the physical identification in
`overlap_current_comparison_matching_dec26.md` (2)–(7) and
`overlap_current_comparison_contacts_dec26.md` §§1–4. The six spin
bilinears, both charged orientations and the neutral sector, and all
24 clover-spinor components survive the change of coordinates. The
reflected tests control both the transformation and its inverse on
the indicated tail. There is no trace projection on the 24 components.
The collapsed odd pair changes sign between the left-source substitution
and field reading. Its bilinear can itself enter a scalar. The scalar
change keeps the normal derivatives and kills the positive tangential
orders by Fourier summation against smooth tests, using uniform
complementary estimates. The limiting covariance changes are finite
local changes on each list. These identifications supply actual
opposite-Weyl propagation in the low reading.

## 3. Spectral resolution and limits

The fixed-order comparison uses the normalized cell, both signed pole
tests including the internal pair, and the one-ended gain
$3C_A I/2+O_J(1+\sqrt I)$. The original path term cancels. The paired
inverse contributes the negative of the returned coefficient in the
logarithm. The wave coboundary telescopes. Joined keeps the four signed
assignments even on increments joined before matching, with their
scalar terms. Gain alone controls two retained rows. The extension
in Interval and Probe is essential.

At fixed plateau and fixed observation level, Interval works above that
level with the actual $J-1$ centered averages and signed modes. The
gain exponent $\delta=\gamma-\theta(p+\gamma)$ is positive after
choosing $\theta$. Probe uses the complete-line functional on the whole
original exterior vector, with either sign of the optional weighted
fine pair. Each coordinate line lies on precisely one side of a
complementary assignment in the square identity. Cauchy–Schwarz
therefore gives Probe (4) on the same undivided law. The rapid error
allows polynomial losses. For measured rows the near term has exponent
$2-6/5-4/20=3/5$. The longer monotone path has two separated stretches,
one avoiding the extra fine site. The summed color pair preserves
root invariance. In the local term the anchor count changes
$a^5 R_k^{12/5}$ to $d^4a R_k^{-8/5}$. These gains justify the
corresponding measured bounds with fixed history costs.

For each positive singular height the projected final argument in
Edges (2) has no kernel component. Moving it beside partner $i$ gives
$(-1)^{i+1}$ for even spectator count. On a singular stratum the
compulsory top form remains on the other slots. Orthogonality uses
whole eigenspaces and removes any count of heights. The method
allows coincident positive heights, saturation together with
propagation and both internal and crossing pairs. In Cuts (3)–(4)
the untouched coefficient is kept whole. The incident-term error
is an integral of norms and absorbs the polynomial cost of the
marks. All-comparison terms use the integrated contact moments
from Table, since an extra polynomial loss there could defeat
the gain. This avoids factoring errors averaged on a shared gauge draw.

The original depth congruence in Common (4) supplies arbitrarily late
candidates on each constant interval before its exit ramp. Each finite
prefix of periods, auxiliary levels, fixed starts and normalized test
classes can be paid there, with the actual growing exterior dimensions
fixed first. Every fixed class then has error tending to zero. On
subsequences retaining the uncut limits one can choose the staircase
starts, paying the second sewing error first and both the remaining
sewing and spectral errors at each later onset. The comparison depth
and the physical starting level are separate. This argument needs
neither a uniform positive exponent over orders nor an interchange
of two unrestricted limits.

Thus at every fixed $b>0$ any required high assignment for $c/a\ge b$
vanishes, including intermediate heights and the full upper tail.
The all-low reading has the already existing uncut limit on that same
sequence. These conclusions persist when the thresholds subsequently
decrease to zero. Physical energy uses the original $c/a$, independently
of the auxiliary mass-response unit. The limit at the bottom can include
a contribution from positive heights approaching zero. A finite kernel
does not exhaust it.

## 4. Contacts, test rows and the earlier leaf

Physical §2 retains the repeated, reversed and subdivided gauge graph,
unblocked and specified shrinking profiles, fixed-anchor rays, all
linear and polar planes with the rank convention, frame columns,
gauge averages, fixed nested widths, the additional grid paths, noisy
and noiseless alternatives, and common internal histories. The square
budgets and absolute Borel costs are those of Fixed limit §5. The
Fourier majorant in Diagonal §4 is summable in $4q$ dimensions and
preserves the profile jets. Truncation uses the uniform unit bounds
before extending to completed rows.

In source order the equation-first term has the positive
$v_i^T C^{-1}v_j$ sign. The combined self subtraction, the fine
ordinary contact, all incident rows and the shared birth
$a(\min(h,h')-1)/2$ occur with their actual arguments. Antisymmetry
removes the factor of two for ordered high pairs. The low subtraction
has one minus per selected pair. The complete kernel contact wedges
to zero against the top form, a cancellation unavailable on an arbitrary
single pair. The output permutation and the final reversal of odd
external labels are separate signs.

D01.1 remains independently credited in its positive-mass domain.
Physical (3) supplies the compatible massless elementary estimate
directly, even for arbitrary sharp subdivisions before gauge integration.
For that pair there is no spectator sum in Edges (2), so the last
inequality of (4) works all the way to the first positive height.
Quaternionic multiplicity and the index modulo four exclude two-slot
kernel saturation. The mixed local table is nondegenerate by the shared
Gaussian clover and polar calculation. D01.2 asks for the full low
contribution on composites. Its proof groups the unmarked remainder
and resolves the specified high factors absolutely. It makes no claim
of arbitrary spectral phase control inside an entire composite low part.

## 5. Checks and limits of this decision

I ran separate in-memory Python and NumPy checks with seeds 452205
and 452206. On complex test rows I compared the ordered determinant
and complementary Pfaffian formula with bordered Pfaffians, testing
repeated heights, a compulsory four-coordinate kernel, interleaved
equations and raw or centered contacts. The first run passed 96
projected expansions and 48 splits with scaled discrepancies below
$3\cdot10^{-15}$. In a second diagnostic my initial recursion skipped
alternate partners. After correcting the enumeration, all 16
twelve-label tests with nonzero one- and two-high terms passed.
The scaled split discrepancy was below $2\cdot10^{-15}$ and the
absolute whole kernel-contact discrepancy below $3\cdot10^{-14}$.
Reversing the subtraction sign failed all 16. These finite checks
only concern algebra.

Record the common delayed prescription and ordered limits with this
decision. It does not cover moving a filtered composite to microscopic
birth, unrestricted moving histories or thresholds, uniqueness across
all selections, or a volume-first statement. The alternative microscopic
current construction and its uncut matching do not supply filtered
equivalence. I find no clause requiring such equivalence for every
alternative representation of the specified physical fields. No
inference about a Hamiltonian mass gap follows.

Signed by OpenAI Codex GPT-6 /root/xugap_review under Li Botao.
