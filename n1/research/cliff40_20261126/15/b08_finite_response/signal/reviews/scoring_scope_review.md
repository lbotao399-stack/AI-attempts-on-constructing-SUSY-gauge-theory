# Independent scientific scope review of the B08 refinement

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/b08_force_signal.  
Proposal and evidence-audit author: ChatGPT, GPT-6 Astra Pro,
/root/b08_transport_closure.  
Scientific parent: 7dba9ad120ce6151420eb2d4e7b653d873c5bbac.

## Decision and scope of independence

**Accept the corrected five-part scientific conjunction and the completion
of Wilson B08.1 at its explicitly bounded finite-regulator prescription
and identity scope.** The other four Wilson parts remain uncredited;
both native routes receive no B08 part credit. Original B08 remains open
for Wilson and partial for the native routes.

This accepts the scientific proposal for map 1.1.0. It does not itself
publish the new assessment or replace the independent implementation
review and actual review-evidence pins required by the proposal.

I authored this packet's separate two-time signal theorem and the
preceding time-smoothing theorem. I did not author the scoring proposal,
its implementation, the gate-1 evidence audit, the PR75 prescription,
the PR158 response theorem, or the original normalization theorem.
None of my newly authored signal results is used to close B08.1.
This is an internal AI scope review, not human refereeing or formal
verification.

I read the corrected proposal, candidate ledger, archived original B08
record and workflow, the gate-1 audit and its primary proof sources,
their cited distinct reviews, and the three native source records.
I independently checked preservation and exact route arithmetic using
Python's standard-library JSON, Fraction and hash functions.
I did not replay the PR158 verifier or the accounting implementation's
test suite for this review; those separate replays are not attributed
to me.

## 1. Preservation of the original obligation

The original three B08 acceptance clauses are preserved verbatim:

1. Specify a gauge-invariant soft-mass renormalization condition and
   prove the required interacting bare trajectory.
2. Control Wilson additive tuning and keep its critical hopping
   trajectory in the required locality and physical-source domain.
3. For the native routes, show that exact axial source symmetry fixes
   the soft-mass coefficient in the complete renormalized local output,
   including induced higher-fermion terms; bare scalar mass zero and
   a free pole do not suffice.

The new conjunction retains them as follows.

| Original requirement | Retained obligation |
|---|---|
| Gauge-invariant physical mass prescription | Part 1 supplies its complete finite definition and identities; part 2 supplies the needed physical well-posedness; part 5 retains physical soft-mass identification. |
| Required interacting bare trajectory | Part 3 supplies actual tuning or sufficient controlled residuals on the required regulators; part 4 supplies one compatible family with the required physical limit. |
| Wilson additive tuning | Parts 3 and 4 retain actual parameter selection and quantitative counterterm control on the prescribed coupling data. |
| Critical locality and complete source domain | Part 5 retains the actual trajectory's domain, normalization, contacts and required uniformities. |
| Native axial symmetry and the full renormalized mass coefficient | Part 5 states this explicitly, including induced higher-fermion terms and separate application to each native normalized measure. |

The original B01, C13 and A09 dependency links remain unchanged.
A finite identity may be established before a later physical supplier;
this is already permitted by the original workflow. The conjunction
requires all the original physical requirements before the parent
can be complete.

I checked the domain qualifications carefully. Part 2 asks for the
conditioning actually used by the chosen construction, with permitted
cutoff dependence. It imposes neither a physical mass gap nor a larger
parameter strip or a cutoff-independent unscaled determinant floor.
A proved equivalent physical prescription must bring its own
well-posedness proof; this is not permission to replace the original
condition without proving equivalence.

A particular endpoint bracket, positive slope, inverse-coordinate
algorithm, or blocking comparison is not made a universal requirement.
Likewise the partition does not demand completion of the full C14/C15
construction as a new prerequisite for B08.

### Controlled residuals, not mandatory exact roots

The original PR75 prescription distinguishes an exact critical root
at one regulator from the trajectory condition

\[
N\,\mathfrak m_N(m_N)\longrightarrow0.
\]

The initial part-3 formulation risked requiring an exact root at every
cutoff. Root identified this overstrengthening; the proposal author
corrected parts 3 and 4 and their conjunction before this review.
The final candidate now explicitly permits quantitatively controlled
residuals sufficient for the displayed original limit. Exact roots,
brackets and uniqueness are required only when the chosen proof uses
them. Part 5's physical identification applies to the same controlled
limit. This correction is necessary for fidelity to the original
acceptance and is included in the reviewed hashes.

The final parts still require actual tuning on the coupling data of
the construction. A fixed-period weak-coupling root or an auxiliary
coordinate zero does not establish that requirement.

## 2. Why Wilson B08.1 is supported

The accepted scope is the actual finite compact functional and its
prescription and differentiation identities. It is not a claim that a
nonzero-determinant trajectory domain or a physical critical mass has
already been supplied.

### Original prescription and source completeness

PR75, at commit 437bce05fdfb2d49052d14d78b1ffa0555028145,
specifies the complete clover probe and the original contractions at
N>=6, 3 dividing N and t=N/3, with periodic links and spatially
periodic, temporally antiperiodic Majorana fields. Its source is the
full compact Wilson law on the original mass cap.

The complete Ward identity retains the Wilson product and Bianchi
defects, the point-split cubic term, temporal seam and every graded
source contact. The specified separated probe has no contact because
the variation is supported away from its original clover support.
That fact does not remove contacts from the underlying source
functional.

Solving the two original scalar Ward equations on their stated
nonzero-determinant domain gives exactly

\[
\mathfrak m
=\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1},
\qquad
\mathfrak m
=m+\frac{b_1\tau_2-b_2\tau_1}{c_1\tau_2-c_2\tau_1}.
\]

The color-invariant currents and complete common normalization make
this a gauge-invariant prescription. The six readouts specify the
prescription; they do not replace the complete source functional.
The physical N scaling is expressly retained.

Defining this quotient on its nonzero-denominator domain is a valid
finite identity statement. Proving that the required interacting
domain is nonempty and quantitatively conditioned is the distinct,
unpaid part 2. No such proof is imported from the algebraic formula.

### Actual finite normalization

The reviewed original normalization proof establishes

\[
Z_m\ge(1+m)^{6V}Z_{\mathrm{gauge}}>0,\qquad m>-1,
\]

with the same original gauge integral on the right. I checked its
operator comparison: every occupation degree is retained, the pairing
factor is mass independent, and transfer eigenvalues are compared
before their temporal powers are taken. The leading gauge-integrated
Pfaffian coefficient is exactly Z_gauge. No pointwise background
Pfaffian positivity or noncommuting-power monotonicity is assumed.

This supplies finite normalization on the original cap, including
negative bare mass. The exponential volume cost in the full-source
bounds remains; it provides no uniform physical conditioning.

### Full parameter and source response

The PR158 proof at 9e1e1902bcf11ccf742f343225146f2ba6a837b8
differentiates the complete original compact/Berezin functional.
The two action marks are the original mass insertion and S_W/4.
The mixed identity is

\[
\partial_\beta\partial_m\widehat O
=\widehat{
\partial_\beta\partial_m O
-(\partial_\beta O)\Sigma
-(\partial_m O)S_W/4
+OS_W\Sigma/4}.
\]

Both marks are even. Compactness and finite Grassmann degree justify
the calculation without a background propagator; every source degree,
including saturated kernel contributions, remains.

The cubic defect carries 1/beta, whose explicit derivative is
-1/beta². Its mass derivative vanishes because the original link
derivative annihilates the scalar mass in D_W. The two-, four- and
six-gluino contributions are therefore handled with their correct
source derivatives, not suppressed by an assumed smallness estimate.

I checked the mixed normalized derivative: it has the numerator mixed
derivative divided by Z, the three negative denominator-derivative
terms, and the positive term
2 times the numerator times both first derivatives of Z divided by Z³.
The common partition cancels from the Ward quotient only by its exact
homogeneity. Field-dependent compensation and transported-source
terms do not disappear.

The original real oriented Berezin substitution with C gamma_5
establishes reality of the six original amplitudes. It preserves the
odd-source order and includes singular physical backgrounds.
The cited distinct curvature-agent review checked the same original
spin frame and source rows.

Exact coefficientwise blocking preserves these identities only with
the complete density, kernel normalizer, source derivatives and
compensation. Products of integrated amplitudes retain two independent
integrations. A derivative at fixed output coupling is only a chain
rule on the stated differentiable coordinate domain; no actual output
map or nonzero physical Jacobian is assumed proved.

These are actual finite-regulator identities with proved inputs.
The unproved determinant, transverse response, tuning, trajectory and
renormalized-output identification remain in parts 2–5. No conditional
physical supplier is being credited as complete.

## 3. Native routes and absence of automatic transfer

I separately read the native mass-endpoint, current-channel and physical
blocking records pinned in the audit.

The endpoint theorem controls the difference between positive bare mass
and the massless source functional at the same cutoff, including
saturated sectors and a stated vanishing bare-mass sequence. Its own
conclusion does not identify a common renormalized physical soft mass
or establish its trajectory.

The current-channel theorem gives exact axial selection and a local
operator classification, while expressly retaining the unproved
renormalized insertion expansion, remainder and contact requirements
for its physical application.

The physical blocking theorem transports the complete source polynomial
and its axial identity, including induced higher-fermion terms. It
distinguishes this exact identity from uniform physical control as
the number of steps grows.

Those records do not supply an audited named native physical soft-mass
prescription together with the complete mass, coupling and source
response required by part 1. They also do not establish the remaining
physical identification and trajectory statements. Consequently zero
new native credit is supported by this evidence. This is an assessment
of the stated records, not a theorem that such a native prescription
cannot be constructed.

The original and four-corner measures remain separate. Shared axial
identities do not transfer a Wilson thermal quotient or establish
equality of normalized measures. The unchanged totals 25 and 26 follow
from this route assessment; they are not numerical constraints imposed
on the revised scoring.

## 4. Exact preservation and accounting checks

My independent parsed-record comparison found:

- The same 75 milestone identifiers.
- Identical original acceptance, dependency, weight and route fields
  for every milestone.
- Identical complete records for all 74 unrefined milestones.
- Every original field of B08 unchanged, with only the new nested
  credit fields added.
- All 225 original aggregate route records preserved.
- All 650 existing evidence records unchanged, with exactly three
  new immutable evidence records appended.
- Only Wilson B08.1 complete among the 15 new part/route assessments.

All nine archived map-1.0 files match the bytes, SHA-256 and Git blobs
in the immutable parent receipt. This independently checks preservation
of the old assessment and renderer files; it does not substitute for
the separately assigned renderer replay.

Direct Fraction arithmetic on the candidate ledger gives

\[
100-1+5\left(\frac15\right)=100,\qquad
75-1+5=79,
\]

\[
25+0=25,\qquad26+0=26,\qquad
40+\frac15=\frac{201}{5}=40.2.
\]

The six category budgets are unchanged. The original B08 parent is
not counted a second time. Incomplete parts receive zero.

This is a change in accounting: an incomplete parent that earned zero
under map 1.0 can contain a completed bounded part worth one fifth
under map 1.1. It must not be reported as a new mathematical advance
of 0.2 under the old map. The new signal and gauge-response results
have their own bounded scopes and are not the source of this
retrospective credit. The separate operational coverage inventory
does not enter this calculation.

## 5. Provenance and publication boundary

I independently checked all 17 current source-copy pins and all 21
entries of the final combined scope snapshot. During review I found
that the preliminary snapshot still hashed the earlier source registry.
The proposal author explicitly refreshed and superseded that receipt;
the final registry and snapshot now match. This was a provenance
correction, not a change of the mathematical evidence.

The proposal and ledger remain marked as pending/proposed in the
reviewed snapshot. This review approves their scientific conjunction
and evidence application at the stated scope. The independent
implementation review, actual commit pinning and the mechanical
promotion of review metadata remain the coordinator's publication work.
There is no invented future review commit and no remote action in this
review.

The accompanying snapshot records the exact final candidate hashes,
primary source hashes, preservation results and rational totals.
Original B08 completion and all four remaining Wilson suppliers remain
unproved and uncredited.

