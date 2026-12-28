# Scope review of the joint physical Ward hierarchy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, author of the new packet.
OpenAI Codex GPT-6 /root/folded_review, separate same-family internal AI reviewer, 28 December 2026 UTC.

**E16.2 scientific ACCEPT** for the complete compatible hierarchy on the selected physical trajectory.

**E15.2 scientific ACCEPT** for quantum consistency and removal of the residual on that same hierarchy, retaining the equation terms and the global anomaly.

I assessed the two complete leaves independently. I made no grade decision. I previously reviewed Probes, Joint and Sites at **7e0473dc47a1eb491232c060d68d9555ea31f3fe**, Curvature at **e5ec62a6a8cf2038f11a4d40d872e6f4eb5f6e36**, and parts of the earlier current comparison. I rechecked their use here. Those earlier reviews by me supply no second independent opinion. I did not author the new proof.

## 1. Exact scope and evidence

The [frozen map 1.34.0](../../milestones/ledger.json) at **1426c33b44a3db7b4da4f3db5b6a9b0a4c9e3e4b** has ledger blob **8fbec700aa52d0577beda717670de3bf9ebd3e2b**. I compared the parent and both child clauses, dependencies, boundaries, allocations and route text with the 1.12.0 and 1.33.0 archives and the candidate. They agree. I used [Ordered Ward §§1–2, 6–7](../../milestones/ordered_ward_1_10.md) and [Workflow §§1–5](../../milestones/workflow.md). The first leaves have their own earlier settings. Here the direct parent proof uses one compatible physical replacement. I did not borrow convergence from the earlier small-mass comparisons.

I read the candidate **9699df226525bda0776d7325281ea70a45c63e78**, tree **73fc0b6fa6007202ff170498cc3362586d98905c**, against main **f9433a47e12cd92df7b35e210f1693d0f94c918f**. The first two rows are the only additions. The last five are present through [#1148](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1148), merge **77a7df94091dfb320a1dc542a0e09da3060d4580**. The ordered proof agrees with **99845a85b45697e51f75487f9f0394b7e0129079**.

| Source | Git blob |
|---|---|
| [Sector jets (1)–(7)](overlap_gap_ward_sector_jets_dec28.md) | 259399b8f7d6f4377470291f4e748f75e66ca870 |
| [WardSectorJets](WardSectorJets.lean) | 2c4250cef2344b9a799eb291de0cc9634000a404 |
| [Probes](overlap_joint_currents_probes_dec28.md) | 489d482a536ee97083e6ef81aaf548cd6744b97e |
| [Joint](overlap_joint_currents_averages_dec28.md) | 19418ac368518e453f997f8a0937614a54ba0354 |
| [Sites](overlap_joint_currents_sites_dec28.md) | 34ebae9a8c9042c1402926c2be9c16d449e5fcca |
| [Curvature](overlap_joint_currents_curvature_dec28.md) | 4c3c8af31f9a9cb92cc69ed726e386abb620a015 |
| [Ordered (1)–(6)](overlap_joint_currents_ordered_dec28.md) | a2106e98cc36c0c0179f8c95f14cdcdd39bf1bb8 |

Retain the cited [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob **693327be07b624cd7c98344da10f6c6bab533fbb**, including Proposition 118.6 and Lemmas 118.7 and 125.5, pp. 954–955 and 1020–1022, with the cited adjoint integration, reconstruction, short-distance and energy estimates. I checked the use of those inputs. I did not derive the upstream estimates from first principles.

[Selection §§1–2](overlap_full_action_selection_dec26.md) fixes the original massless SU(2) adjoint Majorana half-overlap, positive exponent and fixed orientation, smooth positive-type collar times Wilson factor, periodic links, even extents and spin antiperiodic on all four axes. Keep zero angle, trivial imposed center, equal physical sides, the same fitted coupling and local current condition, almost every reference coupling in the selected interval, and the zero-energy selection. First take the cutoff limit at each retained period, then the selected period limit. Every further choice restricts that sequence. There is one division by the original signed vacuum.

## 2. Spectral input before the new subtraction

I used [Sector (1)–(2)](../mass_gap_20261227/gap_sector_dec27.md) **83446d92ef8b538238f644477c7d1870041ae275** with [Nonvanishing (1), (11)](../mass_gap_20261227/gap_nonvanishing_dec27.md) **db9b5c803b8e8a260c570a14ef044d43b34a7564**. The earlier condition on the separated scalar coefficient is material. A free choice of sector gaps would leave the argument incomplete.

* The auxiliary periodic spin torus with magnetic flux in plane 12 uses the physical bare parameters at the same spacing. [Pair (2)–(4)](../mass_gap_20261227/gap_twisted_pair_dec27.md) gives a strictly positive compensated separated pair, with the two physical field factors included. [Functional (1), (7)–(9)](../mass_gap_20261227/gap_periodic_functional_dec27.md) **5b97cfa598c48f5c59d61b9f3732494cbe89a2e7** uses the physical centering in both ensembles and transfers both the null space and the common number and field in the short-distance expansion.
* In Nonvanishing §1 the current shell on a field of weight $w$ gains $3+(w+1/2)+1-(7/2+w)-1/10=9/10$ powers of its radius. Smoothing a fixed finite separating minor preserves invertibility. This transfers the **separated** action of [Symmetry, Theorems 1–2](overlap_schedule_symmetry_dec26.md). The complementary periodic cutoff then kills the expectation of each variation. The neutral scalar projection in Nonvanishing (9)–(10) uses rotations on the physical side. [Ring, Theorem 1(b)](overlap_chiral_ring_relation_dec27.md) makes the closed projection exact up to the same error. Its primitive can diverge since its variation has zero auxiliary mean for each radius. Hence the separated constants agree and the physical one is positive.
* [Descent (5), (9)](../mass_gap_20261227/gap_separated_descent_dec27.md) now permits division by the sector value of the chiral field. [Curl (1)–(20)](../mass_gap_20261227/gap_curl_locality_dec27.md) and Sector (6)–(9) use the earlier local charges on separated words, energy estimates and the stress action. The two induction exponents are $-1/5$ and $(149-3N)/5$ for the decay order $N>55$ also chosen above twice the polynomial growth order. The resulting threshold $e/4$ uses the sector energy cutoff $e$. No uniform threshold or coincident numerical Ward subtraction is required in this chain. The auxiliary torus supplies no physical state or Ward functional.

[Sector identities §1](overlap_diagonal_density_charges_dec26.md) passes the original compact contact identities to slab operators by matrix elements with separated exteriors and then to fibers. These identities include their original numerical coefficients. [Fibers (4)–(6)](overlap_diagonal_density_fibers_dec26.md) preserves the vacuum expectations under the rotations with their local changes. These changes factor across a positive gap. For $n$ boxes of diameter spread $R$ the maximum axial gap is at least $R/(2(n-1))$. Projecting at it kills the mixed logarithm. [Tempered (1)–(2)](overlap_diagonal_density_tempered_dec26.md) bounds the slabs, including internal coincidences. For the sector threshold $0<d_\lambda\le1$ this leaves the exponential in Sector jets (1), sufficient for every fixed momentum derivative in that sector.

## 3. Admissible changes and a common number

[Derivatives (8)](overlap_schedule_derivatives_dec26.md) moves every declared descendant to the test on its own slot before restriction. [Short §1](overlap_schedule_short_distance_dec26.md) also constructs independent polynomial columns for every weight on the common refinement. [Equations (15), (15b)](overlap_schedule_field_equations_dec26.md) extends this to the measured comparison. [Null operators (8), (12)](overlap_schedule_null_operators_dec26.md) supplies both the proper equation terms and the finite changes of products. These facts are essential. One cannot invent independent copies of a physical descendant after passing to the quotient.

In [Null directions (1)–(3)](overlap_gap_ward_null_dec27.md) the free Laplacian is injective on the positive polynomial module **before** equations. The top of the difference with the test Laplacian retains that rank. Convergence of the finite-dimensional projections and invertibility on the top quotient preserve a nonzero minor at some fixed interior level for each weight. The inversion character at weights $w$ and $w-2$ agrees after dividing by the charge character, so charge averaging preserves that top. Both triangular inverses cost at most the weight decrease in derivatives.

The null flow (5) has identity linear term at its endpoint. Its scalar starts at degree two. Differentiating $e^{r_t}Z[\phi_t]$ gives zero by (4), also beside a separated exterior. The source map has a degree-by-degree local inverse. Conjugate the Ward operators **before** dropping the null derivative at the base. The change of representative in [Lift (1)–(2)](overlap_gap_ward_lift_dec27.md) has zero constant insertion and annihilates the transformed product beside every allowed exterior. This is precisely the freedom in Null operators (8).

With the incident weights and levels of Lift, the charge and inversion identity gives the even nonnegative deficit $w_A+s-\Delta-k$ for an output of weight $\Delta$ with $k$ derivatives. Thus
$$
 j=\sum_{\substack{i\in A\\\mathrm{incident\ positions}}}j_i+
        \frac{w_A+s-\Delta-k}{2},
 \qquad \Delta+2j+k=w'_A+s .
$$
For total row order $h=w'_I+s$, the new list has budget $h-k$. The current with $l$ internal profile derivatives has budget $h-1-l$ before the divergence and its internal derivatives. Homogeneous truncation therefore preserves the whole row, also for negative budgets.

The coefficients of the sector logarithms solve a **linear** system. Each complete real row is almost everywhere constant. A single algebraic extension of integration gives the same row value even when its individual higher coefficients have no means. One base coefficient is used at every level. The singleton means are integrable with zero global mean. Finite symmetry averaging preserves every row and these zeros. For a check on the integrability issue, take masses $2^{-n}$ on integers $n\ge1$ and coordinate functions $2^n$ and $2^n+1$. Their difference has integral one although neither has a finite mean. Extending the integral independently for different occurrences would lose this constraint. The proof uses one extension only.

The numerical exponential in Sector jets (7) is local at each finite order. Its inverse uses the positive exponent, then the inverse flow. Suppressing a selected equation output $v[j]-v[0]$ restores exactly the **negative** band $w'_{v,I}<n\le w'_{v,I}+2j$ of Lift (7). For the weights $9/2,3$ and the weight-three output raised once, the quartic term is available at order four, while the unraised pair stops at two. I would reject a zero-residual claim on that fixed reduced system. The frozen clauses permit the existing equation terms. No singleton, physical current projection, unit translation, mixed coefficient $a$, or vacuum-energy choice changes. Individual coincident scalar readings require the inverse transport.

## 4. E16.2

**Assembly.** The physical roster in [Joint scope §§1, 3–5](overlap_joint_schedule_scope_dec26.md), [Evaluation §§1–4](overlap_joint_covariance_evaluation_dec27.md) and Ordered §1 includes all finite polynomial lists, ordered derivatives, both currents, arbitrary stress multiplicity, all elementary coordinates at the admitted widths, both ordinary choices and shared births, corrected equations, nested paths, fixed four- and six-run paths, rays, local columns, gauge averages, unblocked and shrinking rows, the two square budgets and independent six-run curvature. The measured map evaluates the entire common graph, including repetitions, subdivisions, ties, reversed paths and Borel coefficients, on compact joint tests with the stated completions. The actual retained history has its own output bound. Local identities with such an exterior require the stated separation and read margins.

Ordered (1) bounds the full coefficient in variation at fixed splitting resolutions. With the running parameter $y$, retained level $t$, observing level $s$ and scale ratio $M$ there, the bound is
$$
 C_t e^{-c y^{1/5}\log y}+C M_{s,t-1}^{-1/20}.
$$
The retained extraction cost enters the first term only. On the second term the integrated measured bound is independent of $t$. Choose $t$ first, then the cutoff onset. Each surviving weight-four insertion needs at most six inner currents. Restore the three inner steps in reverse order and remove the pair events on the physical side. The joint Fourier estimate leaves shell power $-3$. This gives the same limiting $Z'(\mathcal M F)$ in Ordered (2) on every sublist. No finite mean is replaced by its limit against a divergent stencil.

**Restriction and normalization.** The incidence factor is on each unpaired fine occurrence only. The equation square, scalar forms and full connectors stay in the experiment. Mixed triples consume their labels before extracting the complement. Curvature (5) inverts by restoring the positive exponential on full restricted arrays before undoing the array change. Disjoint nonempty collections cancel by the binomial identity. Ordered (3) cancels any untouched marked multiplier against omission. Repeated occurrences use their actual shared sites. The marked-to-field sign for $p$ odd labels is $(-1)^{p(p-1)/2}$ once, in addition to the graded shuffles. Reflection reverses order, conjugates both finite changes and carries the actual paths. [Matrix (1)–(3)](overlap_original_current_matrix_dec27.md) retains both projections and the physical channel factors, including consumed slots.

**Four real actions.** [Ward (1)–(5)](overlap_full_action_ward_dec26.md), [Measured (4)–(6)](overlap_gap_ward_measured_dec27.md) and Lift (5)–(7) supply the two chiral rows with their conjugacy on this one prescription. The derivative of every previous coefficient participates in repeated actions. The symmetric Hessian kills the antisymmetric improvements on nested plateaus. In source order the mixed bracket has coefficient $-a\,t^\nu_{\alpha\dot\beta}$ on the translation row, with the spin tensor of Ward (4). Equal chiralities give zero modulo equations. There is no choice of subtraction depending on an exterior or vacuum sector. These checks meet the three parent clauses and the retained E16.2 boundary.

## 5. E15.2

**Quantum consistency on the original measure.** I checked [the original transpose (1)–(5)](overlap_gap_ward_ordered_dec27.md) with Ordered (3)–(5). For the marked microscopic multiplier $L_i$, variation $D_i$, original profile current $S_i$, complete defect $B_i$ and supported density $\rho$, the insertion on a coefficient $O$ is
$$
 (L_i-D_i)(\rho O)=((L_i-S_i)\rho+B_i\rho)O-\rho D_iO,
 \qquad B_i\rho=S_i\rho-D_i\rho .
$$
The zero-divergence transpose differentiates the earlier multipliers, currents, velocities and conditional law too. At two positions the term $-D_2L_1$ has positive contact sign in field order. The bounded graph case uses the transpose on the full distribution. The centered profile difference precedes each product change. At order $n$ the segment average costs at most $n a_N^2/6$ times the stated higher test norm, with microscopic spacing $a_N$. The **whole** renormalized Ward expression inherits Ordered (1) by exact equality. Its identification uses the independently established physical current and contact action. The transpose alone would identify no supersymmetry.

**Gauge and translation.** At each shared vertex the two endpoint actions cancel. Open coefficients transform contragrediently. The real adjoint determinant is one, including the same draws and the invariant extensions at rank loss. Measured (6) gives the gauge bracket and the two profile derivatives under rigid translations with their minus signs. A paired point diagonal leaves minus one derivative of the displacement profile after integration by parts, canceled by the positive compensation in (5). On a cell intersection one retains the outward flux for differentiation of the profiles alone. Transport of the whole region cancels it for rigid translation. Together with the repeated source commutator in Lift (6), this proves consistency on physical tests.

**Residual and anomaly.** Section 3 eliminates the numerical right sides of both supercurrent rows and stress simultaneously. The remaining local changes of Ward representative are the allowed equation terms. This accounts also for the derivatives of earlier contacts. The projected graph bound gives equality on joint tests, so there is no additional mixed distribution invisible on tensor tests.

[Saturation (1)–(3)](overlap_mixed_saturation_dec25.md) retains the signed determinant on every compulsory kernel line, including extra pairs of opposite chirality. An ordinary direction can fill a centered slot. A cross form, equation, noise or consumed mixed triple cannot fill a missing one. Before higher mixing, the remaining centered difference $k$ equals the index $\nu$ on each contributing monomial. Matched triples have the same complementary charge. Index locality on the support suffices at finite cutoff. No conditional Pfaffian inverse occurs. For angle $\vartheta$ the two phases give $e^{\mathrm i\vartheta(\nu-k)/4}=1$ in the leading comparison. The input phase must also accompany the removed block. The discrete characters of the supercharges are $-\mathrm i,\mathrm i$. The transported **limiting** functional is periodic. A finite mixed coefficient need not be. For the external center periods of [Axial §§1–2](overlap_schedule_axial_anomaly_dec27.md) the finite undivided character stays
$$
 (-1)^{b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}} .
$$
These are the established anomaly data on the stated domain. The physical functional sums every admitted sector with its original sign. Neither separate vacuum divisions nor individual fixed-index continuum limits through arbitrary higher mixing are required. This meets the three parent clauses and the retained E15.2 boundary.

## 6. Limits and checks

I infer no separate limiting gauge or gluino equation, bare defect estimate, independent limit of each raw variation, edge deformation, symmetry conditional on an arbitrary pinned history, continuum theory on a new center background, or gap uniform in the vacuum label. These restrictions matter for other questions. The two clauses here test the physical renormalized hierarchy and its full Ward combinations. They allow this direct argument. The separate E07, E08, E10 and E12 obligations receive no decision here.

I used git show, git rev-parse, git ls-tree and git diff --check on the named objects. With isolated Python, bytecode disabled and warnings as errors, I matched 93 adjacent local proof pins in Sector jets, Ordered, Lift, Null directions, Measured, the earlier transpose, Subtraction and Connected. I tested 192,400 doubled-weight and degree cases, including 112,320 strict drops, 23,370 restored degrees and 2,912 negative output budgets. I tested the signed sublist inverse and untouched-site cancellation for all binary masks and subsets through seven positions, 21,845 cases. These check finite algebra only. I read the Lean source for the abstract linear extension, averaging and degree identities. I did not rerun the compiler. The analytic bridge to sectors and the microscopic estimates are written arguments.

[AGENTS](../../../AGENTS.md), [Contributing §5](../../../CONTRIBUTING.md), Workflow §2 and the generic validator distinguish a separate completion review from the explicit different-family condition on nondefault grades. The [map 1.7.0 owner choices](../../milestones/revisions.md) record the broader grade-raise requirement. The [frozen transition replay](../../milestones/grade_transition.py) also checks different families and exact receipts on completion. This same-family scientific review cannot serve as such a receipt or as an implementation review. I made no publication or ledger change.

Signed by **OpenAI Codex GPT-6 /root/folded_review** under Li Botao.
Separate internal AI review, without external human refereeing or formal-verification status.
