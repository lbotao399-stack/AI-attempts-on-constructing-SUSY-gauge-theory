# Independent baseline scope review for the adjoint overlap route

Reviewer: ChatGPT GPT-6 Astra Pro, separate agent `/root/overlap_score_review`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).

This is a distinct internal AI scientific scope review. The reviewer did not author the frozen proof packet or the proposed scoring implementation. It is not external human refereeing, formal proof verification, or an implementation approval.

## Decision and immutable input

**Accept an independent baseline of exactly 10/100.** The completed atoms are
`A01, A02, A03, A04, A05, A06, A07, A08, B01`:

\[1+1+1+2+1+1+1+1+1=10.\]

The assessed research input is `0c2c072c82f4277005d65c7e01bd26b176d83e1e` (merged PR #306). The acceptance input is map 1.5.0, ledger Git blob `054ebaff99a26dfeb422657887209afeaa043915`. The proposed map 1.6.0 route addition retains all 75 milestone identifiers, 86 atomic gates, their acceptance statements, dependencies and weights. The six category budgets remain 10, 10, 25, 20, 20 and 15.

| Category | Accepted overlap credit | Budget |
|---|---:|---:|
| A | 9 | 10 |
| B | 1 | 10 |
| C | 0 | 25 |
| D | 0 | 20 |
| E | 0 | 20 |
| F | 0 | 15 |
| Total | **10** | **100** |

This recognizes already-published overlap mathematics for the first time; the route registration itself has **zero new mathematical increment**. It does not add ten points to Wilson. The other route totals remain 25, 26 and `1012/25=40.48`; the maximum coherent-route headline therefore remains 40.48. Target 51 is not established.

## Reviewed physical scope

The prescribed theory uses SU(2) links, one complete adjoint Majorana field, the literal donor `overlap=(1+chir polarity(H))/2`, the same `D_m=m+(1-m)overlap`, one fixed site-spin-color Berezin orientation, periodic gauge/spatial fields and antiperiodic temporal fermions. Spatial extents are at least two, the temporal extent is even and at least two, `beta>=0`, and the assessed physical mass domain is real `m>=0`. The separately discussed negative-mass continuation is a polynomial/sign statement, not a theorem that its gauge integral cannot vanish.

The declared smooth positive-type plaquette factor is part of every complete numerator and denominator. The reference integral is full product Haar measure. No admitted component, zero mode, saturated source coefficient or spin/color component is dropped.

## Full-credit decisions

| Atom | Weight | Accepted full statement and proof scope |
|---|---:|---|
| A01 | 1 | The packet fixes SU(2), one complete adjoint Majorana field, the explicit compact supported gauge weight, donor overlap normalization, real nonnegative mass range, site-spin-color orientation, thermal seam and intended fixed-volume ultraviolet then spatial-volume/zero-temperature limit prescription. Evidence: `n1/research/overlap_adjoint_20261205/README.md` sections Complete regulator and boundary prescription, `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 1-3. |
| A02 | 1 | The complete compact-link Haar domain and weight are explicit. Central plaquette weights are gauge invariant; the full overlap matrix transforms by the actual adjoint orthogonal congruence, whose determinant is one. The same transformation transports every source row and the Berezin orientation. Evidence: `n1/research/overlap_adjoint_20261205/gauge_weight.md` sections 1,4, `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 2,4. |
| A03 | 1 | The complete CD_m is skew; its Pfaffian is the finite polynomial with one fixed Berezin orientation. The real positive-mass path to m=1 fixes the same orientation on every admitted component, including zero crossings and topological components. Evidence: `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 1-3. |
| A04 | 2 | Every ordered insertion is a complementary Pfaffian minor or its full-row multilinear expansion. This fixes odd parity, permutations, repeated/coincident coordinates and all zero-mode saturations; the same source rows transform covariantly under finite gauge transformations. Evidence: `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 2,4. |
| A05 | 1 | The finite-matrix alternative applies to this exact finite overlap functional: the complete declared plaquette product and direct finite Majorana polynomial are retained with their fixed normalization. The smooth gauge cutoff is explicitly part of every numerator and denominator; no infinite determinant, fine factor or field-dependent normalization is removed. Evidence: `n1/research/overlap_adjoint_20261205/gauge_weight.md` sections 1, `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 1-5. |
| A06 | 1 | At fixed physical gauge spacing the operator is an exact finite matrix function of uniformly gapped H. The uniformly convergent binomial formula represents that same spectral function; no unresolved auxiliary cutoff or formal infinite determinant is part of the physical definition. Every finite source coefficient therefore has an exact finite definition. Evidence: `n1/research/november_majorana_transfer_20261201/adjoint_full_operator_audit.md` sections 2-4, `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 1-5, `n1/research/overlap_adjoint_20261205/marked_locality.md` sections 1-2. |
| A07 | 1 | For every declared finite lattice, beta>=0 and real m>=0, the full vacuum integral is finite and strictly positive. Positive m uses one globally oriented positive Pfaffian; at m=0 the free thermal operator is invertible and an open positive-weight neighborhood has positive Haar measure. The rest of the admitted domain and saturated sources remain. Evidence: `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 3-5, `n1/research/overlap_adjoint_20261205/gauge_weight.md` sections 1. |
| A08 | 1 | The full smooth gauge weight times every smooth-row source minor extends smoothly by zero inside a larger kernel-gap collar. Differentiating its complete Haar integral gives all test, gauge-weight and fermion-source derivatives, including the new cutoff-factor derivative, without a dropped boundary term or division by its zeroes. Evidence: `n1/research/overlap_adjoint_20261205/gauge_weight.md` sections 4. |
| B01 | 1 | The exact full overlap kernel has an explicit finite-hop polynomial approximation and exponential operator/local-dependence tail with constants independent of volume. The complete plaquette product has finite local dependence; all spin, color, topological components and zero-mode source minors remain in the same declared regulator. Evidence: `n1/research/november_majorana_transfer_20261201/adjoint_full_operator_audit.md` sections 2-4, `n1/research/overlap_adjoint_20261205/marked_locality.md` sections 1-2, `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` sections 1-5, `n1/research/overlap_adjoint_20261205/gauge_weight.md` sections 1. |

A05 is applied through its finite-matrix alternative: the exact overlap spectral function and every finite weight are retained. No new normalization or missing fine determinant is concealed. A06 follows because the gapped finite spectral function is the actual definition; its uniformly convergent binomial representation introduces no unresolved auxiliary determinant limit. These are applicability checks for the new route, not weakened acceptance statements.

A01 does not earn a physical Hamiltonian or a zero-temperature existence theorem. A04 earns the exact bare coordinate-source and coincidence polynomial; the temporal/reflected insertion theorem B04 and renormalized current/composite contacts remain separate.

## Every remaining atomic gate

The complete 86-row machine-readable review, including unchanged acceptance hashes and exact rational weights, is [overlap_baseline_review.json](overlap_baseline_review.json). Each incomplete atom has zero credit.

| Atom | Status | First missing full-criterion condition |
|---|---|---|
| A09 | partial | The exact axial source law and even-index statement are proved, but the external one-form-center background, its gauge consistency and the mixed center-axial response are not yet constructed for this regulator. |
| B02 | partial | Positive pure-gauge transfer is proved. Joint gauge-Majorana reflected positivity for all physical words, or a vanishing normalized asymptotic defect, is missing. |
| B03 | open | No joint prelimit temporal source representation with its reflected adjoint, test norm, time-shift bounds and controlled B02 defect is constructed. |
| B04 | partial | The complete coordinate-source polynomial fixes bare coincidence signs, but the B03 temporal/reflected representation, its adjoint, time-word composition and contact map are not constructed. |
| B05 | partial | The complete massive Gram bound is volume independent, but the physical B04 temporal/reflected source norm and all time-word/contact structure required by this acceptance are missing. The massless microscopic density bound has an extensive volume loss. |
| B06 | partial | The microscopic overlap kernel has uniform local gauge dependence. The actual normalized physical source embeddings, temporal composition, contacts and reflected-norm approximation between boxes are missing. |
| B07 | open | No common spatial subsequence of the full physical time-word algebra with the required uniform source/reflection bounds is established. |
| B08.1 | open | No gauge-invariant physical soft-mass renormalization prescription with complete finite-regulator responses is fixed for this overlap route; the bare scalar parameter and finite axial Jacobian do not supply it. |
| B08.2.1 | open | No actual finite regular domains of such a physical mass prescription on one simultaneous coupling family are proved; vacuum nonvanishing alone is insufficient. |
| B08.2.2.1 | open | No absolute nondegeneracy calibration for an actual physical mass prescription is proved; the source-free partition lower bound is explicitly not that calibration. |
| B08.2.2.2 | open | No conditioning theorem on actual critical tuning/trajectory domains of an overlap physical mass prescription is proved. |
| B08.3.1 | open | No complete actual physical critical singularity/residual geometry or alternative full physical tuning theorem is supplied. |
| B08.3.2 | open | No actual complete electric/magnetic current-response theorem or alternative full physical tuning theorem is supplied. |
| B08.3.3 | open | No actual negative-side physical tuning signal on a common required construction family, or alternative complete physical tuning proof, is supplied. |
| B08.3.4 | open | No actual positive-side physical tuning signal on the same family, or alternative complete physical tuning proof, is supplied. |
| B08.3.5 | open | No admissible exact physical masses or quantitatively controlled residual witnesses satisfying the complete existence quantifiers are constructed. |
| B08.3.6 | open | No actual complete-current normalization/local transport supplier in its stated physical source form, or alternative complete physical tuning proof, is supplied. |
| B08.4 | open | No compatible interacting mass/coupling trajectory has been constructed with the required physical soft-mass limit. |
| B08.5 | open | No critical full-source domain and no identification of the declared physical zero-soft-mass condition with the complete renormalized output coefficient, including induced higher-fermion terms, are proved. |
| B09 | open | No actual common massless/coupling trajectory simultaneously satisfies physical-source, chiral and positivity hypotheses or the whole-space boundary prescription. |
| B10 | open | No complete quantitative scale construction and joint positivity/chirality construction have been matched on this same source-complete regulator. |
| C01 | partial | The negative-mass Wilson kernel H is uniformly gapped, and the massive physical matrix has a positive-mass inverse bound. Neither is the actual fine fluctuation operator of a specified first physical blocking map with its averaging normalization. |
| C02 | partial | Full overlap locality and a one-link trace-norm response are proved. The complete fine inverse and actual averaging maps, separated trace ideals and all their derivatives are not yet specified. |
| C03 | open | No full renormalized fine determinant for an actual blocking map, its subtraction prescription, all first-four-link vertices and rooted remainder bound is supplied. |
| C04 | partial | A factorial-free microscopic Pfaffian Gram estimate is proved, but no actual complete coarse quadratic/mixed-source fine-integration output with rooted derivatives and a common determinant/source radius is supplied. |
| C05 | open | No exact physical gauge-and-gluino blocking map with Haar disintegration, physical Majorana dilation, full contact normalization and complete coarse image is constructed. |
| C06 | partial | The finite microscopic axial/source law is exact. Its coefficientwise transport through normalized repeated non-Gaussian physical blocking, accumulated contacts and scale factors is missing. |
| C07 | open | No actual gauge-integrated complete coarse fourth-degree coefficient or rooted full spin/color/position interaction bound is derived. |
| C08 | partial | Each finite-cutoff normalized hierarchy is continuous at m=0. The frozen packet does not yet provide one explicit mass trajectory controlling every fixed polynomially bounded smooth-row family with declared volume dependence. |
| C09 | open | The actual compact overlap regulator has no computed complete one-loop logarithmic coefficient including its full blocking factors and declared normalization. The continuum adjoint coefficient alone is insufficient. |
| C10 | partial | The complete microscopic coefficient-vector norm is explicit and handles zero vacuum coefficients. The joint product, contraction, conditional integration and physical rescaling estimates for an actual coarse map are absent. |
| C11 | open | No actual physical blocking good-field charts and volume/step-uniform full-source gauge-integration theorem are supplied. |
| C12 | open | No complement/rough-sector estimate in the complete joint blocking norm with source weights and summable scale/spatial combinatorics is supplied. |
| C13 | open | No actual post-integration relevant/marginal extraction and bound on every generated higher-fermion interaction are supplied. |
| C14 | partial | All source sectors and a mass-uniform one-scale coefficient-vector price are retained. Its extensive volume and temporal-cutoff dependence do not establish the required physical-resolution infrared/source integrability. |
| C15 | open | No complete quantitative physical block proves actual output membership in every next-step input hypothesis. |
| C16 | open | No actual nonperturbative ultraviolet recursion is solved at fixed physical renormalization data. |
| C17 | open | No actual common one-step theorem is iterated with cutoff/depth-independent constants and summable physical-unit remainders. |
| C18 | partial | The actual single-scale vacuum lower bound and complete density upper bound are explicit. Vacuum extraction, common-history normalization and uniform physical source ratios through the actual induction remain missing. |
| D01 | open | No common interacting-trajectory physical two-point cutoff convergence after the full gauge integral is proved. |
| D02 | open | No higher-source physical test-space bounds and cutoff convergence/tightness uniform in the required limits are proved. |
| D03 | open | No continuum distributional seminorm bounds and compatible coincident extensions of the generating hierarchy are constructed. |
| D04 | open | No single common continuum sequence for the entire graded physical hierarchy and its consistent source identities is constructed. |
| D05 | open | No noncoincident renormalized interacting continuum witness is established against the complete relevant Gaussian/Wick prediction. |
| D06 | open | No full Euclidean four-space hierarchy with continuous translation and Spin(4) covariance is constructed. |
| D07 | open | No same-hierarchy full graded continuum reflection positivity is established through the declared limits. |
| D08 | open | No complete full-space hierarchy satisfying the required reconstruction conditions and no corresponding physical Hilbert-space/Poincare reconstruction are supplied. |
| D09 | open | No renormalized local fields are realized as closable operator-valued distributions on physical domains with energy bounds and graded locality. |
| D10 | open | No common controlled physical-volume/joint limit with volume-uniform distributional source bounds is established. |
| D11 | open | No constructed full-space limit is proved to preserve the interaction witness, normalization, renormalization conditions and complete target-theory data. |
| D12 | open | No specified extremal/clustered positive-energy continuum vacuum representation is constructed. |
| E01 | open | No complete dimension-nine-halves current-breaking/mixing basis for the actual overlap regulator symmetries is classified. |
| E02 | open | No complete separated bare supercurrent divergence identity with the actual fluctuating gauge-force coefficient and zero-mode source limits is derived. |
| E03 | open | No actual supercurrent-spectator coincident contact coefficient, vacuum diagonal subtraction and quantified smooth-test remainder are derived. |
| E04 | partial | A generic smooth-source Haar identity is available, but the specified physical current/source rows and covariant average have not been constructed and differentiated with every required zero-, two- and four-position minor. |
| E05 | open | No actual local gauge-covariant high-energy current-pair subtraction with a vanishing normalized physical-trajectory remainder is constructed. |
| E06 | open | No complete regulated full untwisted supersymmetry Ward functional is derived with all action, measure, source, averaging and domain terms. |
| E07 | open | No physically normalized estimates make every actual overlap-regulator supersymmetry defect vanish along one common physical limit. |
| E08 | open | No complete nonperturbative local expansion/control of the actual supersymmetry-breaking insertion is established. |
| E09 | open | No renormalized supercurrent distribution with one physical transformation normalization and spectator-independent mixing is constructed. |
| E10 | open | No same-continuum-functional renormalized gauge/gluino Schwinger-Dyson identities with arbitrary composite contacts are established. |
| E11 | open | No full separated continuum supersymmetry Ward identities for arbitrary physical insertions and both chiralities are established. |
| E12 | open | No complete renormalized single-supercurrent transformation-contact distribution is determined for the physical generating algebra. |
| E13 | open | No compatible renormalized overlapping multi-supercurrent products and local algebra/stress contacts are constructed. |
| E14 | open | No same-theory renormalized stress tensor with translation Ward contacts and physical momentum normalization is constructed. |
| E15 | open | No complete physical renormalized gauge/SUSY/translation consistency theorem removes or proves vanishing of every residual quantum breaking. |
| E16 | open | No one compatible full renormalized untwisted supersymmetry source hierarchy with all currents, stress and contacts is closed. |
| F01 | open | No physical renormalized supercurrent or localized supercharge approximants on quantitative physical domains are constructed. |
| F02 | open | No infrared convergence of charge approximants on a specified dense physical domain is proved. |
| F03 | open | No limiting physical charge has proved time independence and controlled boundary flux. |
| F04 | open | No physical supercharges have proved closability, closed domains and Majorana adjoint relations. |
| F05 | open | No common dense domain invariant under physical charge products, translations and observables is constructed. |
| F06 | open | No physical charge commutator is identified with the full renormalized supersymmetry action on the observable algebra. |
| F07 | open | No limiting charge operator has proved Lorentz spinor covariance and translation compatibility on its domains. |
| F08 | open | No physical mixed charge anticommutator is proved equal to the same reconstructed four-momentum with the required coefficient. |
| F09 | open | No same-chirality physical charge algebra and allowed surface-sector terms are proved on a common domain. |
| F10 | open | No constructed physical vacuum is proved in every charge/adjoint domain and annihilated by all of them. |

The B08 children preserve the existing equivalent-prescription alternatives. The review does not impose the Wilson endpoint method on an overlap construction: a proved complete alternative physical tuning theorem can discharge those children exactly as the current acceptance permits. Bare mass zero, even index or a finite axial Jacobian does not prove that full alternative.

## Why the strongest finite estimates do not earn extra baseline points

The gap `H^2>=1/2` is a gap of the negative-mass Wilson kernel used to define overlap. C01 requires the actual fine fluctuation operator and physical averaging normalization of a specified blocking map. The all-order marked kernel locality and single-link trace ideal are useful B01 suppliers, not a substitute for the absent C01/C02 fine maps.

The massive Pfaffian Gram estimate is factorial free and volume independent, but B05 requires the B04 physical temporal/reflected source norm, time-word products and contacts. Neither its mass pole nor the complete microscopic full-density estimate proves the missing massless physical-resolution bound C14. The latter retains an exponential total-volume price and temporal-cutoff dependence. It is not an induction theorem for C18.

C08 is a precise nearby research target: the frozen packet proves continuity at each fixed cutoff, while the unchanged criterion asks for an explicit common mass trajectory controlling every fixed polynomially bounded smooth-row source family and all saturated sectors, with volume dependence declared. A later proved quantitative trajectory can earn that one point under the same map; this baseline does not pre-award it.

## Evidence identity and review boundary

All following files were read at the immutable research input and their local Git blob identities checked. Earlier distinct reviews were used at their explicitly stated analytic scopes; no finite numerical diagnostic was promoted to a uniform theorem.

| File | Git blob SHA |
|---|---|
| `n1/research/overlap_adjoint_20261205/README.md` | `951540d9bd96d41cd44c824652becfe5846325c0` |
| `n1/research/overlap_adjoint_20261205/gauge_weight.md` | `b48862a87ad76d1e70707bb647f582671a73238f` |
| `n1/research/overlap_adjoint_20261205/measure_and_chiral.md` | `1fd51842e3580d4434ec28a75565c891257b1d13` |
| `n1/research/overlap_adjoint_20261205/marked_locality.md` | `0b5c0f5b8866befacdf4454b1467a008cdf697c7` |
| `n1/research/overlap_adjoint_20261205/measure_and_marked_review.md` | `c443e47a161454a566a7daebf718b80650282c18` |
| `n1/research/overlap_adjoint_20261205/review_gauge_and_locality.md` | `938b5a6e1e6c1980690495a8deb3eb1b1979bd7b` |
| `n1/research/overlap_adjoint_20261205/review_marked_and_holonomy.md` | `af55e356ce63b8d8d9c4560dcf9e192a5d5978b2` |
| `n1/research/overlap_adjoint_20261205/source_transfer.md` | `5de693fbbb271667ea7f78201aab83a687ccf5e4` |
| `n1/research/november_majorana_transfer_20261201/adjoint_full_operator_audit.md` | `e0df2c4aea51bad1a8258f4d1d01f2cfa63d50e8` |

No new scientific numerical test or local Lean build was run for this accounting review. The final scoring implementation still needs an independent preservation/accounting check: unchanged old route records and source history, exactly 100 total points, 86 leaves, exact rational arithmetic, frozen map-1.5 evidence, regenerated catalog/assessment, and actual immutable review/evidence pins. This report accepts the scientific baseline, not unseen validator changes.

**Signed:** ChatGPT GPT-6 Astra Pro `/root/overlap_score_review`, under Li Botao.
