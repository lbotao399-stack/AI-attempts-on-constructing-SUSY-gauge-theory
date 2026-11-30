# Complete electric origin test: exact center integration and remaining physical gap

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, original Wilson–Majorana B08.3, independent BV/QME line.
Input [PR #231](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/231),
`a00e789ab1062eeca85dc33fa8f1c42cccb71fce`, tree
`dd2d335aa89241f018e3f607e496b88f7d113a50`.

**Result:** exact complete-source center sums give smaller physical-error
upper matrices, including a strict first-diagonal improvement for all
prescribed periods and masses. Summing the source-invariant signs before
squaring removes the large conditional covariance found by the full
nine-family contraction. No actual integrated electric origin exclusion,
same-mass numerator sign bracket, determinant margin or admissible
small-ratio family is certified. Reviewed score remains **1011/25 = 40.44**;
target 40.45 is not reached and no completion credit is assigned.

## 1. Original physical target and unchanged scope

Retain the exact original source family and parameters

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,\qquad
J=\lceil64\log N\rceil-2.
\]

The inherited strict physical Wronskian gives

\[
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\widehat\tau_1=\widehat\tau_2=0.
\]

The open task is an actual joint signed exclusion of this electric
origin on the possible numerator-zero set, together with actual
same-mass numerator endpoint signs, or the original family

\[
\widehat\delta_N(m_N)\ne0,\qquad |m_N|\le1/2592,
\qquad N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\]

All complementary Pfaffian polynomials, singular retained charts,
electric and magnetic sources, even and odd signs, all contacts, both
electric character boundary pieces, both thermal arcs and independent
physical histories remain. The normalized targets retain the actual
\(\widehat c_2^2=(Z_Nc_2)^2\) divisor and their complete error matrix
retains \((Z_Nc_2)^4\). The fixed-period relative factor below supplies
no lower bound for that actual current. Direct Ward, the ledger,
assessment, criteria and previous research packets are unchanged.

## 2. Complete-source results

### Electric center pairing

[The analytic calculation](analytic/complete_electric_center_pairing.md)
negates all original spatial links on the two slices \(t-1,t+1\).
Both complete electric response polynomials change sign. The complete
probe, adjoint Wilson matrix and every Pfaffian polynomial are unchanged.
The four affected temporal cuts contain exactly \(12N^3\) plaquettes.

Pairing the full integrals under this substitution retains the actual
signed physical Wilson weight, in an explicit hyperbolic-sine formula.
For the character error it removes the full even squared remainder.
The removed matrix is positive semidefinite and its first diagonal
entry is strictly positive at every prescribed period and mass.
All three source products and the physical weighted mixed term remain.

The same substitution excludes a pointwise nonnegative nonzero linear
combination of the two complete source polynomials with gauge-independent
coefficients. It does not exclude a positive combination of the actual
integrated responses. No weighted cancellation is inferred from Haar
cancellation of the unweighted source.

### Complete selected-sign contraction and its conditional obstruction

[The contraction calculation](contractions/complete_electric_center_contraction.md)
sums every selected temporal-link center sign in the two complete sources
and their nine products under \(w^2,ww_J,w_J^2\). The exact factorized
tensor retains all off-diagonal source products and all original
complementary Pfaffian coefficients. At \(N=36\) it covers

| Complete original quantity | Exact count |
| --- | ---: |
| Selected temporal links | 559872 |
| Marked sink edges | 62208 |
| Marked probe edges | 2 |
| Source-invariant signs | 497662 |
| Sink/probe leaf-pair slots | 26873856 |
| Possible complete source groups | 186627 |
| Ordered products of source groups | 34829637129 |

The factorized formula covers all these products; it does not claim to
materialize their billions of fermion coefficients or evaluate the
remaining continuous Haar integrals.

Completing the square in the full conditional remainder gives an exact
nonnegative Schur term. On compatible aligned vacuum-star data at the
unchanged \(N=36,J=228\), its ratio to the squared finite vacuum mean
lies strictly in

\[
(2^{495605},\,2^{495609}).
\]

The proof gives a coefficient greater than one for every admitted period
on an open set of conditional boundary data. Compatible balanced stars
give coefficient zero. Thus this is a conditional obstruction for the
original squared-remainder certificate, not a global physical
nonexistence result. An independent omitted-tail calculation reproduces
the displayed binary bounds without importing the author's interval
arithmetic implementation.

### Constructive removal of that conditional variance

[The exact amplitude calculation](averaging/complete_vacuum_mean_integration.md)
performs all source-invariant center sums before the squared remainder.
Its `vac` factors contain precisely the unmarked selected stars above;
`mark` contains every remaining plaquette factor. Those inherited
subscripts label factors of the original weights. Exact integration gives

\[
\widehat\tau_i-\widehat\tau_i^{\mathrm{char},J}
=\int dU\,\widehat\tau_i(U,m)
\left[
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}w_{\mathrm{mark}}
-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}w_{J,\mathrm{mark}}
\right].
\]

The brackets are full normalized sums over the specified center signs,
with all remaining links retained. Squaring this entire amplitude
integrand gives a valid smaller error matrix. Its exact difference from
the former matrix is the full conditional variance, including the
covariance of \(w_{\mathrm{vac}}\) and \(w_{J,\mathrm{vac}}\) with
coefficient \(-2\). It composes with the preceding electric center
pairing. All six physical readouts and the partition function retain
their original integrals and normalizations.

For the actual aligned stars, the finite-cutoff endpoint intervals prove

\[
\boxed{
2^{-811}<
1-\left[\frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]^{497662}
<2^{-810}.}
\]

This is the relative error of the conditional vacuum mean only. The full
marked difference, its mixed product, the complete sources and the
remaining Haar integration still require bounds. The means depend on
the remaining links and cannot be canceled against the actual current.

### Actual endpoint search: full mass reflection

[The endpoint calculation](endpoints/complete_mass_reflection_defect.md)
uses the original finite substitution \(\lambda\mapsto i\gamma_5\lambda\).
Here \(K,W\) are the complete central and Wilson differences of the
original action:

\[
(i\gamma_5)^TC D_W(m)(i\gamma_5)=C(K-W-m),
\qquad
e^{-\frac12\lambda^TC(K-W-m)\lambda}
=e^{-S_f(-m)}e^{\lambda^TCW\lambda}.
\]

Every term in the finite Wilson insertion is retained,
with both full insertions for each two-history numerator or determinant
product. The six exact readout signs are \((-,+,+,-,+,-)\) in the
original order \((c_1,c_2,s_1,s_2,\tau_1,\tau_2)\). The complete
linear and cubic Ward contacts of the insertion are included.
This relates the numerator at \(m\) to inserted sources at \(-m\);
it does not establish \(P(m)=-P(-m)\) or either physical endpoint sign.

## 3. Evidence, attribution and replay

| Contribution | Author | Distinct internal AI review | Primary exact method groups |
| --- | --- | --- | ---: |
| Complete electric center pairing | `/root/current_margin_audit` | `/root/signed_acceptance` | 2 |
| Complete selected-sign contraction | `/root/staple_tensor_extension` | `/root/signed_acceptance`; independent arithmetic by `/root` | 3 |
| Complete mass reflection | `/root/signed_acceptance` | `/root` | 2 |
| Exact vacuum amplitude integration | `/root` | `/root/current_margin_audit` | 1 |

All authors and reviewers are ChatGPT, GPT-6 Astra Pro. This is internal
AI review, not external human refereeing or formal proof verification.
The independent arithmetic review adds zero primary groups. There are
**8 primary exact method groups**, not eight physical integrations.
The auxiliary finite Grassmann checks do not replace the full original
fermion theory. All-period conclusions rely on their written analytic
proofs; finite geometry and arithmetic replays check only their declared
finite statements.

`input_provenance.json` binds 13 exact source copies and 8 inherited
repository input declarations: 18 original paths and 15 distinct blobs,
all at the pinned input commit. It also binds the three unchanged
canonical ledger, criterion and assessment files. The separate
[acceptance audit](acceptance/acceptance_review.md) records the original
86 atomic leaves and the unchanged route totals 25, 26 and 1011/25.
The endpoint author's own contribution is accepted only through the
separate root review.

Run the frozen packet from the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_electric_origin_20261129/verify_packet.py --replay
```

The gate checks the manifest, original source bytes, protected files,
distinct review bindings and scoped acceptance, and replays the four
primary programs plus the independent arithmetic program read-only.
Dependencies are pinned to SymPy 1.14.0 and mpmath 1.3.0. The scoped
workflow explicitly checks out the published pull-request head and
records its commit and tree. Hosted execution and remote preservation
require a separate postpublication audit; local acceptance does not
pretend to supply them.

## 4. Remaining estimate and handoff

The next needed calculation is the complete remaining signed electric
center together with the variance-reduced source-weighted square on an
actual enclosure of the possible numerator-zero set, or an exact
positive integrated separating combination. It must produce a strict
origin-exclusion margin and retain the actual full-current divisor.
Actual same-mass numerator endpoint signs are also needed, unless the
original admissible small-ratio family is directly obtained.

The B08.3.3, B08.3.4 and B08.3.5 acceptance statements remain open with
their existing weights. No uniqueness, slope condition, exact root or
full fixed-period quadrature requirement is added. No task ownership,
route criterion, direct Ward evidence or ledger state is changed.
