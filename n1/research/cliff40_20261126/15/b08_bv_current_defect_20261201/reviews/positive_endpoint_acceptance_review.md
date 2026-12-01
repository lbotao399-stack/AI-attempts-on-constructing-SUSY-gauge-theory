# Distinct acceptance review: the explicit actual positive endpoint

1 December 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_new`, distinct from the proof author
`/root` and executable/constant auditor `/root/endpoint_structure`.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.4, PR239.
Input commit: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

**Decision: accept the whole existing atom
`wilson_majorana:B08.3.4` under the unchanged criterion and weight.**
The final proof supplies an explicit common-family upper endpoint with
a strict complete original numerator margin at every required cutoff.
Its separately verified manifest declares the same auxiliary interval
for the still-pending negative side. The original critical-mass cap
remains mandatory under B08.3.5. No critical mass or small residual in
that cap is proved.

This is an internal AI mathematical and acceptance review. It is not
external human refereeing or formal verification. The review author
did not write the main scientific proof, its checker, or the common
construction manifest. The reviewer independently checked the
normalizations, source-volume cancellation, coefficient bounds,
cutoff quantifiers and frozen acceptance, and replayed the final
checker without changing it.

## 1. Exact accepted artifacts

Paths are relative to
`n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201`.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `mass/complete_heavy_mass_polynomial_margin.md` | 12506 | `35fe0d6ed80a5c67c127a7fd123172029a08df5ce29b03d3144cbde90551b3e2` |
| `mass/verify_explicit_positive_endpoint.py` | 19542 | `ccb9446a57f7b04ade65e3955154b01ab4f00c9a558a50ebe2fcaeef5aa22a57` |
| `mass/explicit_positive_endpoint_receipt.json` | 8025 | `e85ef9c3408d1004110f17394c07bc1c2ccc294a19162481b2078ae1e7b76c00` |
| `construction_manifest.json` | 2611 | `87b64ac8f1352f02a901363639c394ccfba41f2e86998e54a0a4894c6d1a41ab` |

The canonical input ledger has Git blob
`907edb7ca9bf348b5ca547bb87503470527a657d`. Its atomic requirements and
weights are not rewritten. The associated
[scope and mass-domain audit](acceptance_scope_and_mass_domain_audit.md)
records the exact original prescription, the complete bounded inventory,
and the interpretation used in this review. The JSON acceptance receipt
binds the four artifacts above and the exact score arithmetic.

## 2. The precise accepted theorem

For every integer N at least 36 divisible by three, the construction
keeps

\[
t=N/3,\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N,
\]

and the same original theta-zero, unfluxed Wilson–Majorana law. Its
two auxiliary search sides are

\[
m_N^-=-1/2592,\qquad
m_N^+=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]

The upper side is an integer greater than one. Every exponent is an
integer on the entire declared regulator set. Selection needs no
numerical physical integration, no unknown coefficient, no exceptional
coupling and no cutoff-dependent adjustment of the running constant.

The reviewed equations (4) and (19) prove the raw and original normalized
strict positive margins. In particular,

\[
\frac{P_N(m_N^+)}{Z_N(m_N^+)^2}
\ge
\frac{288(m_N^+)^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}(m_N^++8)^{12N^4}}>0,
\]

\[
\frac{\widehat\delta_N(m_N^+)}{Z_N(m_N^+)^2}
\ge
\frac{288(m_N^+)^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}(m_N^++8)^{12N^4}}>0.
\]

The determinant statement supplies regularity of the same rational
Ward quotient at that upper side; it earns no separate atomic award.
The source law, every clover leaf, the temporal seam, all four spinor
outputs and both independent integrated factors in each product are
the original ones.

## 3. Independent mathematical check

### Inherited coefficients and signs

The source calibration, Git blob
`7045cdbdfecc4a2fb134032bbe202d44d89764ef`, supplies the exact numerator
degree and positive leading coefficient. The determinant anchor, Git
blob `78763b28c179c38dea01e473f99fcab8df8c4a31`, supplies its degree and
positive leading coefficient. Their lower constants are 288 and 3072
with the same exponential and beta factors. The reviewer read both
exact sources and confirmed their hypotheses cover every beta in the
declared logarithmic family.

Substitution of beta equal to four times log N gives the common smaller
leading-coefficient floor

\[
\frac{288}{N^{192N^4}(416\log N)^{4N/3}}.
\]

The identities used here are

\[
10816=104^2,\qquad104\cdot4=416,\qquad48\cdot4=192.
\]

The paper correctly treats both leading coefficients, their strict
static signs and their full-spinor calculation as inherited. The
review does not count them again as new separate scientific results.

### Complete source bounds on the complex circle

The original Wilson matrix, rather than a changed transfer normalization,
is used on the auxiliary mass circle of radius 16. Each complete paired
one-axis hop is unitary: the color shift commutes with its Clifford
matrix, the square of that matrix is the identity, and the full product
with its adjoint is the identity. The temporal shift includes its
antiperiodic sign. Consequently the displayed bounds

\[
\|D_W(0)\|\le8,\qquad
\|D_W(m)^{-1}\|\le1/8,\qquad
\|D_W(m)\|\le24
\]

hold on the entire complex circle. The inverse is used only there.
At physical kernel strata the original source is still its finite
Pfaffian minor; no inverse is substituted for it. The oriented vacuum
Pfaffian has absolute value at most 24 to the power six times N to
the fourth. Both charge-conjugation readout matrices have norm one.

The original clover definition is one eighth of four unitary differences.
Its norm is at most one. In the original anti-Hermitian color-generator
normalization, the squared color coefficients of each plane sum to at
most four. The full six-plane Clifford Gram is four times the identity.
Thus the complete local current row has squared Hilbert–Schmidt norm
at most 96. The S0 row has the same norm, and the T0 row has bound 48.
These are norms of all four outputs and all color inputs, with no
selected spinor direction.

The spatial-volume step is essential and is correct in the final paper.
The original point-probe amplitude is first rewritten **after the full
integration**, using spatial translation invariance, as one over N cubed
times two full sheet sums. It is not replaced pointwise at one gauge
configuration. Distinct source sites occupy distinct fermionic columns,
so each full sheet row has squared norm at most 96 times N cubed.
The complete source bound is therefore exactly

\[
\frac{96N^3}{N^3}\frac18\,24^{6N^4}
=12\cdot24^{6N^4}.
\]

The centered temporal difference has total absolute weight one. It
does not add a factor two. The original real Wilson gauge weight is
at most one and Haar measure is normalized. All six unnormalized
readout amplitudes therefore obey this same bound after full gauge
integration. Each original product keeps its own independently
integrated factors. For each of the two polynomials separately this
gives the circle bound 288 times 24 to the power twelve times N to
the fourth.

No physical quotient is evaluated at complex mass. Cauchy's formula
is applied to the raw finite polynomials, which are entire even if
the normalized quotient has poles elsewhere.

### Every lower coefficient is controlled

Cauchy's formula at radius 16 bounds the absolute coefficient of power
k by the full circle bound divided by 16 to the power k. Summing every
lower coefficient gives

\[
288\sum_{k=0}^{\infty}16^{-k}
=288\frac{16}{15}
=\frac{1536}{5}<512<576.
\]

The finite physical sum is strictly smaller than the infinite geometric
bound. This statement applies separately to P and the unnormalized
determinant. It is not a sum of their two tail budgets. No lower
coefficient, hopping path, thermal image or gauge region is removed.

Multiplying the chosen endpoint minus one by the common positive
leading-coefficient floor gives exactly

\[
576\cdot24^{12N^4}
\left(\frac N{\log N}\right)^{4N/3}
>512\cdot24^{12N^4}.
\]

Here zero is less than log N, and log N is at most N minus one,
strictly less than N. At a real mass at least one, each lower power
is bounded by the next-to-leading power. Subtracting all lower
absolute coefficients therefore leaves at least the positive leading
floor times that next-to-leading power. This is the full-polynomial
inequality in equations (14)–(15), and proves both raw margins with
their exact stated exponents. The argument covers every required N;
it is not inferred from testing a finite prefix.

At N equal to 36, the reviewer independently checked the factorization

\[
m_{36}^+=1+2^{705439057}3^{665128032}13^{48}.
\]

The checker was amended before review freezing to verify precisely
those prime powers, matching the final paper's stated verification
scope.

### Normalization and the whole paired interval

The all-mass signed partition theorem, Git blob
`d69be5f68cfd7e2d4b1cea9757565efb5be63d92`, already holds for beta at
least one and every real mass greater than minus one. The entire
declared paired interval lies in that domain. The original normalized
source amplitudes are therefore real continuous functions on it.
Possible interior Ward-determinant zeros are not excluded or ignored.

For positive real mass the same full hopping estimate gives a Pfaffian
absolute bound of (m plus eight) to the power six times N to the fourth.
The signed positive partition is no larger than this absolute bound.
Dividing the raw strict inequalities by its square gives exactly the
normalized margins in equation (19). The argument neither replaces
the signed physical law by an absolute-Pfaffian probability nor uses
a source-free bound as a substitute for the numerator sign.

## 4. Every clause of the existing positive-side atom

| Frozen requirement | Evidence and acceptance |
|---|---|
| Same construction family and paired intervals as the negative side | `construction_manifest.json` jointly declares both sides for B08.3.3 and B08.3.4, with the unchanged lower mass, one explicit upper mass and every required cutoff. The negative sign remains unproved. |
| Strict original positive numerator at each upper side with adequate margins | Equations (3), (4), (15), (19) give the explicit mass and raw/normalized positive margins for every three-divisible N at least 36. |
| One fixed running constant and the same coupling data | K0 is exactly one throughout. Beta equals four times log N at every cutoff. No separate upper coupling, shrinking constant or finite-prefix coupling is used. |
| Same physical output coupling if prescribed | The declared allowed construction is the original bare logarithmic family and contains no separately prescribed output-coupling condition. No required output constraint is replaced by a different held-fixed parameter. |
| Complete original physical numerator and source content | Original oriented Pfaffian minors, full clover, all spinor/color rows, all paths and thermal signs, original volume normalization and both independent integrated products are retained. The bound controls every polynomial coefficient. |
| Actual physical signal rather than a reference or conditional comparison | The inherited coefficients and all new bounds are for the original compact Wilson integral. The endpoint depends only on N and the stated exact integers. No unknown physical coefficient or unproved ratio hypothesis remains. |
| Alternative whole-parent discharge clause remains available | No restriction on other complete physical constructions is added. This decision uses the displayed one-sided sign route and does not claim the alternative complete-parent theorem. |

The mass-domain point was reviewed against the original PR75 Condition
RC and the exact frozen refinement. The original critical witness is
required inside the signed cap. The isolated sign clauses require
one verified paired search interval and do not explicitly require
every auxiliary side to be inside that cap. Their scope separately
retains actual admissibility and all original tuning clauses in
B08.3.5. The larger auxiliary interval is therefore admissible for
this one-sided supplier **only with the original critical cap still
retained**, as the final manifest and theorem explicitly do.

This is not acceptance of a critical mass outside the cap. Even a
future opposite lower sign would still require localization of a
usable original root or controlled residual witness in the cap, with
all original quantifiers. Interior determinant conditioning and the
physical scaled residual are not inferred from an upper endpoint.
The old current and conditioning estimates are not asserted outside
their original proved domains.

## 5. Independent replay and publication boundary

The reviewer read the final exact checker and independently ran:

```sh
python -I -B mass/verify_explicit_positive_endpoint.py
```

It exited zero. Its entire standard output matched
`mass/explicit_positive_endpoint_receipt.json` byte for byte.
The two primary groups retained the complete six-plane Clifford and
color algebra, all four spinor positions, all 192 positions in the
inherited rational-link fixture, all four paired hops, all 96 clovers
and the antiperiodic seam. The second group checked the exact Cauchy
constants, complete-polynomial inequalities and prime powers. The
program also checked the immutable hashes of its four imported inputs.

The finite fixture validates the displayed algebra; it is not a
physical Haar evaluation and is not used to infer the all-cutoff
statement. The arbitrary-cutoff proof is the analytic estimate
reviewed above. The checker assigns no scientific credit by itself.

The accepted atomic change, and only that change, has exact weight
one twenty-fifth. The independently reconstructed input and reviewed
output are

\[
\frac{1011}{25}+\frac1{25}
=\frac{1012}{25},\qquad 40.44+0.04=40.48.
\]

No criterion, weight, native route or already completed atom changes.
The inherited highest-coefficient proof receives no separate award.
The three current-form/transfer-defect notes receive no additional
endpoint credit. B08.3.3, B08.3.5, B08.4 and B08.5 remain incomplete;
original B08.3 and B08 also remain incomplete.

This review records mathematical acceptance of the exact bytes above.
It does not claim they are already merged or change a canonical ledger.
The immutable research evidence and this review must be published
before the separate scoring change uses them. The scoring PR must
retain every frozen criterion and weight and change only the accepted
Wilson atom with its required generated records and provenance. The
current repository publication rules remain in force.
