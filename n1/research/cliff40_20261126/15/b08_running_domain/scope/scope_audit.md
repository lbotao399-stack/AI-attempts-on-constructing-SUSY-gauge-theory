# B08.2: prior evidence, genuinely new domain target, and score constraints

Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`, under
Li Botao. Machine receipt date: 27 November 2026 UTC. This is a scope
audit and refinement recommendation, not a final acceptance of an
unwritten theorem. The prior map-1.1.0 implementation was authored by
this agent; the proposed new domain proof is authored separately by
`/root`.

## 1. The unchanged acceptance

The exact ledger at PR 166 head
`ed2bcc35a92203f9da1ea5862642689017b81e69` has Git blob
`96e842a10d61d49bfd4afbf0053baa0eb655fbe2`. B08.2 is **partial** for all
three routes and carries one fifth of B08's one point. Its complete
acceptance is:

1. Prove actual physical normalization and the nondegeneracy needed to
   evaluate the declared mass prescription on the parameter domains used
   for tuning and the required trajectory, with cutoff dependence
   sufficient for those uses.
2. For the original Wilson Ward quotient, control its original normalized
   determinant at the original physical separation and scale. Any
   reference comparison must establish the actual complete physical
   coefficient comparison on the same domain.
3. A proved equivalent physical prescription may use its own necessary
   well-posedness statement; this part does not require a physical
   spectral gap, an arbitrarily larger parameter strip or a particular
   proof method.

The Wilson-specific clauses require the conditioning needed on the
**actual interacting mass/coupling domains used for the original physical
sequence**. They explicitly say that an ordered limit at one fixed period
does not establish this coupled domain. They retain the full common
normalization and every transported coefficient after all required
independent integrals; contact Gram positivity and normalized auxiliary
kernels do not supply the determinant bound. The complete parent B08
still requires the original physical mass prescription, actual bare
tuning, compatible trajectory and its physical locality/source domain.
[Exact current ledger](sources/current_ledger.json).

The original condition is RC: `N >= 6`, `3 divides N`, `t = N/3`,
`g_N^2 = K_0 / log N`, and the physical limit is `N * Ward mass -> 0`.
Exact roots are one sufficient tuning method. The fixed-terminal-coupling
variant RC-prime is a different construction and is not supplied by a
theorem at the prescribed bare coupling. [PR75, sections 2 and 6](sources/pr75_updated.md).

## 2. Already proved facts that cannot receive new credit

### 2.1 Original mass polynomiality and normalization

PR75 already proves polynomiality of every complete unnormalized
mass-independent insertion and writes the original Ward numerator and
determinant as polynomials in the bare mass. Its stated upper degree is
`12 N^4`. It explicitly defines the critical set by the numerator zeros
off the determinant zeros and retains the two-, four- and six-gluino
marks. This is Claude Code's original contribution under Li Botao,
preserved in the later cited revision
`f88b6b493c9b0122facf9e8e0f131d9263e2319d`, Git blob
`d816ea77ee0583dfcd8c400ff978b31adf7b27d1`.
[PR75, section 3](sources/pr75_updated.md).

The complete-mass-mark theorem sharpens the unnormalized degree for an
insertion of `2 k` gluinos to `6 N^4 - k`. Its equation (5) already gives

\[
Z_m\ge(1+m)^{6N^4}Z_{\rm gauge}>0,\qquad
0\le\partial_m\log Z_m\le\frac{6N^4}{1+m},\qquad m>-1.
\]

This is actual signed thermal normalization; it does not assume
pointwise positivity of every background Pfaffian.
[Complete mass marks, sections 1–3](sources/mass_mark_bounds.md), current
input blob `be6aca4101d45a3e0580ba484cd4b27219efadf1`.

The previous B08.1 credit used the original prescription and complete
finite identities. Reusing these facts as inputs for a new theorem does
not earn them a second share of credit.

### 2.2 The compact weak-coupling theorem is stronger than a bare sequence

The exact source is
`43e9be571916c970549ea327bff3f362dd98b2b1`:
`n1/research/wilson_compact_ward_root/README.md`, Git blob
`8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`.
[Theorem and sections 1–3](sources/compact_ward_root.md).

It proves a strictly positive ordered limit for `N^9 delta / g^4` on
every compact interval of `z = N m`. The convergence first at fixed `N`
and then as `N` grows yields the following existing statement: for every
sufficiently large fixed allowed `N`, there is a positive coupling
threshold depending on that `N` below which the **actual complete
compact determinant is nonzero** on the stated mass interval. Section 3
also proves an actual simple critical root in its narrower interval at
these couplings. This is not merely an existence statement about an
unidentified subsequence of volumes.

The threshold has not been bounded on the prescribed simultaneous
coupling `g_N^2 = K_0 / log N`. The source explicitly leaves that
uniformity open. Consequently, restating fixed-`N` nonvacuity, real
analyticity, or local persistence near its existing nonzero point cannot
justify a new 0.1 credit.

### 2.3 Other positive results do not silently supply the missing result

The full physical transfer theorem proves an injective transfer at
positive Wilson coupling and `0 < kappa < 1/6`; it does not prove that
the complete original clover marked operator is nonzero or has more than
one absolute transition energy. Its exact pin is recorded in
[the current determinant source registry](sources/signal_registry.json).

The original physical-flux theorem proves a positive electric **kinetic**
contact in section 5. It expressly leaves the magnetic and coherent
commutator pieces separate and does not infer strictness for the full
physical-current determinant. The full-current equality exclusion is
therefore still open at that scope. [Physical flux, section 5](sources/physical_flux_current.md)
and [its review](sources/physical_flux_review.md), both at
`f9f766ed7f5649b8df767512e0050915d6aaf50a`.

## 3. New candidate theorem that merits review

The proposed stronger result has four connected parts. They must be
proved for the original compact physical insertion, not merely for a
reference polynomial.

1. **Separation-dependent exact degree.** The full Wilson matrix is
   affine in `m` and has nearest-neighbor range. A complete two-gluino
   minor between slices separated by `t` has no inverse-mass term before
   the required number of hops. The resulting proposed bounds are

   \[
   \deg_m\hat c_i\le6N^4-t-1,\qquad
   \deg_m\hat\tau_i\le6N^4-t,\qquad
   \deg_m\hat\delta\le12N^4-2t-1.
   \]

   Clover link leaves do not move the gluino endpoints. The centered
   time derivative in `tau` moves the endpoint to `t-1` or `t+1`; the
   lower separation is `t-1`. The argument must use a convergent full
   inverse at large mass only to establish polynomial coefficients, then
   extend the resulting exact identity through every singular background.
   It must not remove physical field modes or source degrees.

2. **The original running coupling, for one co-countable set of fixed
   constants.** At every sufficiently large allowed `N`, the coefficient
   functions in the mass polynomial are entire in the Wilson inverse
   coupling. The old compact theorem gives a nonzero value at that `N`.
   Therefore the set of positive inverse couplings where the mass
   polynomial is identically zero is contained in the discrete zero set
   of a nontrivial entire coefficient. Pullback by
   `beta_N = 4 log N / K_0` and union over the countably many allowed `N`
   leaves at most countably many excluded positive values of `K_0`.
   Every other fixed `K_0` works at **all** sufficiently large required
   periods. A specified `K_0` is not automatically certified unless this
   exclusion is verified or its choice is included in the existence
   statement. The common good set need not contain an open coupling
   interval.

3. **Explicit mass-domain width and relative response.** At those
   couplings, the full mass polynomial has at most `12 N^4 - 2t - 1`
   complex roots counted with multiplicity. In every real interval of
   length `L` inside the original signed cap, deleting their real parts
   gives a gap. Its central half yields a closed subinterval of length at
   least

   \[
   \frac{L}{2(12N^4-2t)},
   \]

   whose distance from every complex root is at least

   \[
   \frac{L}{4(12N^4-2t)}.
   \]

   Exact polynomial factorization then gives the candidate bound

   \[
   \left|\partial_m\log|\hat\delta|\right|
   \le\frac{4(12N^4-2t-1)(12N^4-2t)}{L}.
   \]

   Normalizing the **two independent amplitudes** gives
   `delta = hat delta / Z_m^2`. The already proved normalization response
   adds exactly `12 N^4 / (1 - 1/2592)` as a valid uniform upper bound on
   the original signed cap. The constant-polynomial case has no roots and
   must be covered explicitly. The full numerator, cubic Ward defect and
   complete underlying source polynomial remain present.

   Applying the same root-gap argument to the product of the partition
   and the unnormalized determinant gives a complex disk with no zero of
   either denominator. Its radius is

   \[
   \frac{L}{4(18N^4-2t)}.
   \]

   Every allowed finite source coefficient is analytic there because its
   complete numerator is polynomial in mass and its physical partition
   denominator is nonzero. This adds a common finite domain for the full
   source hierarchy, without a uniform norm or repeated-blocking claim.

4. **Explicit exclusions.** These domains are selected by the denominator,
   with no established critical location. Their relative response bound
   has no physical absolute anchor for `|delta|`. It supplies no endpoint
   signs, nonzero mass slope, exact or approximate critical roots,
   uniformly visible current signal, physical mass matching or interacting
   trajectory. Neither two-dimensional analytic uniqueness nor a finite
   exceptional set in mass prevents an entire prescribed critical graph
   from lying in the determinant zero set. None of those conclusions may
   be inferred.

The sharper degree and the joint countable-exception theorem with
explicit interval/relative-response control were not found in the audited
prior sources. The audit searched the available current-tree research
text, prior B08 packets, current ledger and workflow, and the exact
original compact, PR75, complete-mass-mark, source-transfer and physical
current sources. This is a bounded source audit, not an assertion that
every statement on every external branch has been searched.

## 4. Scoring recommendation, conditional on the new proof and review

Map 1.1.0 has five atomic fifths. Its current rules cannot award 0.1 for
partial completion of B08.2. Under that unchanged map, the proposed
theorem leaves B08.2 partial and the score at `40.2`.

A new version can legitimately split the **uncredited** one fifth of
B08.2 into two atomic tenths, provided the conjunction retains every
original B08.2 clause. The scientific separation is:

| Proposed atomic obligation | Required scope | Candidate evidence |
|---|---|---|
| Running-domain nonvacuity and finite regularity | Actual normalization and nonempty regular mass-condition domains at every required cutoff on one specified allowed simultaneous coupling family, preserving the original full source prescription. State the cutoff dependence and any exceptional parameter set. | The complete new four-part theorem above, if accepted. Fixed-period nonvacuity alone does not qualify. |
| Conditioning on the actual tuning and trajectory domains | All remaining original B08.2 requirements: normalized physical determinant scale and conditioning sufficient for the chosen tuning argument on its actual domains, complete same-law coefficient comparison when used, and all independent integrals. Relate the usable domain to the original physical sequence. | Remains unproved. A regular interval chosen without locating the tuning domain does not qualify. |

The theorem's particular polynomial factorization is a sufficient method
for the first obligation, not a new universal requirement of B08.
Similarly, no fixed power law for an absolute determinant bound, global
strip, mandatory endpoint bracket, physical gap, RC-prime coordinate or
extra C14/C15 requirement is added. An alternative complete proof of the
original well-posedness requirement remains admissible. Native criteria
must keep their own physical mass prescription; no Wilson determinant is
imposed on the native measures.

The isolated proposal retains B08.2's old statement and route assessments
directly as the uncompleted parent record. Its new children are B08.2.1
and B08.2.2. All five old parts keep one unit over the root B08 divisor
five; the B08.2 group alone has child divisor ten and two units of one.
The weights are absolute point weights and are not multiplied again by
the parent weight. The six atomic leaves have the equivalent weights:

\[
\frac2{10}+\frac1{10}+\frac1{10}
+\frac2{10}+\frac2{10}+\frac2{10}=1.
\]

The required retrospective control is to reassess the **old evidence
alone** under the revised rubric. Neither new tenth should then be
complete, so the old-evidence baseline remains

\[
40+\frac2{10}=\frac{201}{5}=40.2.
\]

Only the distinct accepted new running-domain theorem could then change
that same revised-map score to

\[
40+\frac2{10}+\frac1{10}=\frac{403}{10}=40.3.
\]

Native totals remain 25 and 26 unless separate actual native evidence
closes a revised obligation; this audit found none. The original Wilson
B08 stays open and its full B08.2 conditioning group stays partial. A
passing accounting test cannot substitute for the separate theorem scope
review. If that review rejects the candidate theorem or the split, retain
the existing score.

## 5. Provenance and disposition

Every saved source has an exact connector-observed Git blob and SHA-256
in [source_registry.json](source_registry.json). The live issue receipt is
[issue149_read_receipt.json](issue149_read_receipt.json). Sources missing
as canonical paths at the current PR head were read at their actual
immutable historical commits; their imported copies and exact registry
pins remain in the current packet. No source content or author
attribution was rewritten.

No canonical accounting edit, new score assignment, ownership claim or
remote write was made. This recommendation is ready for a distinct review
of the actual new proof and any subsequently proposed refinement.
