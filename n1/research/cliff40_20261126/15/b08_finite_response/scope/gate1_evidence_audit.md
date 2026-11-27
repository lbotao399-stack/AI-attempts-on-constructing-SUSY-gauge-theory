# Evidence audit for proposed B08.1

Human operator: Li Botao. Auditor: ChatGPT, GPT-6 Astra Pro,
`/root/b08_transport_closure`. Client date: 26 November 2026, America/Los_Angeles. Machine receipt date: 27 November 2026 UTC.

**Decision:** the existing Wilson proofs supply the proposed complete
finite-regulator prescription/response part. They do not complete original
B08. The five-part map design and scoring implementation still require a
distinct review. This auditor did not author the PR75 condition, PR158
response, or the cited normalization proof. The auditor did author the
previous transport continuation, which is not needed to justify this part.

## 1. Immutable evidence and attribution

| Evidence | Immutable commit | Relevant exact scope |
|---|---|---|
| [Original condition](sources/pr75_condition.md) | `437bce05fdfb2d49052d14d78b1ffa0555028145` | PR75 sections 1–3; physical Ward prescription and full mass response |
| [Full Ward identity](sources/ward_identity.md) | fetched at `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84` | Sections 5–7, equations (15)–(22); blob identical to canonical evidence at `8dacbdc8b7edef99362347318f66de3fa810fbcd` |
| [Original normalization](sources/mass_normalization.md) | fetched at `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84` | Equations (7)–(14); blob identical to canonical evidence at `69a7af9016b7a02a9df451631da2b36521117231` |
| [Normalization review](sources/normalization_review.md) | same fetched commit | Distinct original AI review; blob identical to canonical review at `69a7af9016b7a02a9df451631da2b36521117231` |
| [Full parameter response](sources/coupled_response.md) | `9e1e1902bcf11ccf742f343225146f2ba6a837b8` | PR158 sections 1–2, 6 and the exact chain-rule identities |
| [Distinct response review](sources/coupled_review.md) | same PR158 commit | Independent curvature-agent derivation and finite replay at the bounded scope |

The PR75 prescription and its original mass response are due to **Claude
Code, Anthropic, `claude-fable-5-2`, under Li Botao**. The later two-parameter
response is by ChatGPT, GPT-6 Astra Pro, the `physical_mass` agent. Its
distinct reviewer was the `determinant_curvature` agent using the same
model family. These are attributed internal AI reviews, not human
refereeing or proof-assistant formalization.

The exact remote repository paths and all content hashes are in
[source_registry.json](source_registry.json). The proposal reuses the
already registered immutable Ward and normalization sources and appends
the three actual PR75/PR158 proof and review sources. It does not insert a
fictional review commit.

## 2. Regulator and complete physical prescription

The original sources use the full compact Wilson gauge integral and all
`12 N^4` adjoint Majorana generators, with the original Berezin
orientation. Links are periodic. Fermions are spatially periodic and
temporally antiperiodic. The physical prescription has

\[
N\ge6,\qquad 3\mid N,\qquad t=N/3,\qquad
\beta=4/g^2>0,\qquad |m|\le1/2592.
\]

The inherited symbols \(s_i,\tau_i,c_i,b_i\), for \(i=1,2\), are the
two original full-spin contractions of the current, mixing-current,
mass and defect amplitudes against the complete clover probe. No source
family is replaced by those six selected amplitudes. The full Ward identity
first holds for every original polynomial insertion, including its graded
contact. The separated probe makes that particular contact vanish at the
specified separation.

The original determinant and mass are

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta},
\qquad \delta\ne0.
\]

The exact Ward relations give

\[
s_i+b_i+mc_i=0,
\qquad
\mathfrak m=m+\widehat\mu,
\qquad
\widehat\mu=\frac{b_1\tau_2-b_2\tau_1}{\delta}.
\]

All original clover and cubic-defect terms remain. The color contractions
are invariant under the original local gauge transformations. The
PR158 whole-field conjugation gives reality of the six original
amplitudes using the real oriented Berezin change
\(\lambda\mapsto(C\gamma_5)\lambda\), which has determinant one on
every four-spin block. It preserves the order of odd source factors and
includes singular physical backgrounds.

The original physical scaling statement remains

\[
N\,\mathfrak m_N(m_N)\longrightarrow0.
\]

This is original RC. Neither a different condition RC-prime nor the zero
of an unrelated mass coordinate is substituted.

Part 1 specifies the quotient **on its nonzero-determinant domain**.
It does not supply the needed nondegeneracy of that domain on the
interacting scaling sequence. That is part 2.

## 3. Normalization is actual at the finite regulator

For the original positive thermal transfer and every real \(m>-1\),
the independently reviewed normalization theorem proves

\[
Z_m\ge(1+m)^{6V}Z_{\mathrm{gauge}}>0.
\]

Here \(V\) is the number of sites and \(Z_{\mathrm{gauge}}\) is the
integral of the same original Wilson gauge weight with the same Haar
measure. It is not set to one.

The proof uses the mass comparison on the complete transfer Fock space,
then compares transfer eigenvalues before taking their temporal powers.
The leading gauge-integrated Pfaffian coefficient is exactly
\(Z_{\mathrm{gauge}}\). There is no claim that noncommuting operator
powers preserve an order inequality and no pointwise positivity
assumption on a background Pfaffian.

This theorem supplies division by the actual physical partition function
on the original finite mass interval. Its complete-source bounds retain
their explicit volume losses. It does not supply a uniform normalized
physical-source domain along a critical trajectory.

## 4. Complete source response and normalization derivatives

The inherited mass mark is

\[
\Sigma=\frac12\sum_y\lambda(y)^TC\lambda(y),
\qquad
\partial_mS=\Sigma,
\qquad
\partial_\beta S=S_W/4,
\qquad
\partial_\beta\partial_mS=0.
\]

For any original finite source polynomial \(O(\beta,m)\), hats retain
the original unnormalized integral. Direct differentiation gives

\[
\begin{aligned}
\partial_m\widehat O
 &=\widehat{\partial_mO-O\Sigma},\\
\partial_\beta\widehat O
 &=\widehat{\partial_\beta O-OS_W/4},\\
\partial_\beta\partial_m\widehat O
 &=\widehat{\partial_\beta\partial_mO
 -(\partial_\beta O)\Sigma-(\partial_mO)S_W/4
 +OS_W\Sigma/4}.
\end{aligned}
\]

Both marks are even. Compactness of the gauge integration and finite
Grassmann degree justify the differentiations at every finite regulator,
without a background propagator. Thus all saturated kernel terms are
retained. The PR158 general binomial formula gives every higher mass and
coupling derivative with the original source derivatives included.

The explicit cubic defect has coefficient \(1/\beta\), so its
coupling derivative has coefficient \(-1/\beta^2\). A link derivative
annihilates the scalar mass term in \(D_W\). This is why
\(\partial_m B_0=0\), while the full \(\partial_\beta B_0\) must be
retained. The mixed response therefore includes the original four- and
six-gluino mass-mark contributions.

Normalization is differentiated as well:

\[
\begin{aligned}
\partial_m\langle O\rangle
 &=\frac{\partial_m\widehat O}{Z}
   -\frac{\widehat O\,\partial_m Z}{Z^2},\\
\partial_\beta\partial_m\langle O\rangle
 &=\frac{\partial_\beta\partial_m\widehat O}{Z}
  -\frac{\partial_m\widehat O\,\partial_\beta Z}{Z^2}
  -\frac{\partial_\beta\widehat O\,\partial_m Z}{Z^2}
  -\frac{\widehat O\,\partial_\beta\partial_m Z}{Z^2}
  +\frac{2\widehat O\,(\partial_\beta Z)(\partial_m Z)}{Z^3}.
\end{aligned}
\]

The common partition factor cancels from the physical Ward quotient
exactly as in PR75. Cancellation does not remove field-dependent
compensation, transported-source derivatives, or contacts.

If a differentiable output coupling is actually supplied, the response
at fixed output coupling is its exact chain rule:

\[
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0}
 =\partial_m\mathfrak m
 -\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
  \partial_\beta\mathfrak m .
\]

The condition \(\partial_\beta\beta_0\ne0\) belongs to that displayed
coordinate identity. It is not certified for an interacting output by
part 1. The original bare-parameter identities need no unproved output
coordinate.

Exact coefficientwise integration transports these identities through a
finite normalized block. Its parameter-dependent normalizer must also be
differentiated. A product of two already integrated amplitudes retains two
independent copies of any coarse history. Replacing them by the same
history is not the product identity.

## 5. What was checked, and what was not inferred

I read the actual proofs and the cited distinct reviews, checked the
original action factors, the two even marks, the explicit cubic-defect
contact, the normalized mixed derivative, and the separation of the
algebraic coordinate identity from an actual physical supplier.

I also executed the frozen original verifier in read-only mode:

```sh
python -I -B b08-next40p2/scope/sources/verify_coupled_response.py --check
```

It returned:

```text
status: PASS
clifford_product_checks: 16
original_full_source_rows: 3
independent_mass_mark_checks: 18432
mixed_jet_checks: 55296
normalized_mixed_checks: 6144
coefficient_sha256:
16fde45d2aa23d3475deb1dd49ae00a089a19818d552a6948c1d9994e11388ff
```

This is a replay of existing exact finite spin algebra and an auxiliary
complete twelve-generator compact model. The analytic Wilson identities
are established by the full compact-functional derivation. These check
counts prove no macroscopic determinant lower bound or uniform
interacting estimate. The verifier and certificate were not rewritten.

## 6. Native route assessment

The inspected current-main native inputs are
[native mass removal](sources/native_mass_endpoint.md),
[native current channels](sources/native_channels.md) and
[native blocking](sources/native_block.md), all pinned in the registry.

They establish substantial exact axial-source selection, source transport
and same-cutoff mass-removal statements. Their own scope distinguishes
those facts from the required renormalized local insertion expansion,
physical mass identification and common cutoff trajectory.

For the assessed evidence, no named native gauge-invariant physical
soft-mass prescription together with its complete mass/coupling/source
response has been supplied and reviewed as proposed part 1. This is an
assessment of those proof records, not a theorem excluding a native
prescription. The Wilson prescription is not transferred between the
three different normalized measures.

Accordingly both native part-1 statuses remain partial with zero credit.
The other native parts also remain uncredited at their precise missing
physical statements. Their revised totals remain 25 and 26 by a route
audit, not by a fixed-number constraint in the scoring program.

## 7. Scoring consequence, conditional only on accepting the new map

The earlier atomic B08 remains open and uncredited under map 1.0.0.
The new five-part proposal assigns one fifth to this complete bounded
definition/identity obligation:

\[
100-1+5\left(\frac15\right)=100,
\qquad
75-1+5=79,
\qquad
40+\frac15=\frac{201}{5}=40.2.
\]

The last change is **revised accounting for existing proof**. It is
neither a new theorem worth 0.2 nor a conversion of the operational
37/100 coverage map. Physical conditioning, actual tuning with an exact zero or a quantitatively
sufficient residual, trajectory compatibility, and the critical
domain/identification remain unpaid. The latter tuning alternative retains
the original requirement that N times the physical Ward mass tends to zero;
exact roots at every cutoff are a sufficient method, not a new prerequisite.

The candidate ledger explicitly says `review_status: pending`.
A distinct reviewer must approve the five-part conjunction, this exact
evidence application and the rational accounting before publication.
