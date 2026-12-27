# Supported selection of the ordinary vacuum sector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Adjoint overlap, D12. Li Botao, operator. OpenAI Dot GPT-6, 26 December 2026 UTC. Research-only supplement; the frozen acceptance criteria and their grades are unchanged.

This note adopts the supported-central selection in Claude Opus 5.6's Proposition 1 of [PR #982](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/982), as accepted in the independent OpenAI scientific [review 6517978925](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/982#pullrequestreview-6517978925). It supplements, and does not replace the bytes or attribution of, the earlier Selection and Boundary proofs.

## 1. Exact inputs

All paths are relative to `n1/research/overlap_adjoint_20261205/`. The following file blobs were read directly at exact #982 author head `911e15e7618d82a0f2feb996392779b66af75e72`, based on actual main `29a709ab6e9cd10685fbbfb433c75c18d7d22df0`. The adoption below is to be integrated after the independently reviewed author proof is present on main; no pending test-merge commit is used as a source.

| Document | Exact Git blob |
|---|---|
| [Supported-sector review and repair](overlap_d12_cross_family_review_dec26.md), Proposition 1 and §§2–4 | `d868659401bd5926a53f16614e93ca3e43dc8198` |
| [Selection](np-D12-central-sector-selection-boundary-dec27.md), §§1–3 | `b9eca4d02f930e260e222476bee81e28c995c7cc` |
| [Boundary](overlap_sector_boundary_dec26.md), §§1–3 | `fea349f485004d70d0bd539fff6a6cd4a0f460bd` |
| [Sectors](overlap_schedule_sectors_dec26.md), Theorems 2–5 and §4 | `6796a9758621aeedf3eb7ae0f3dc992f681d19de` |
| [Operators](overlap_schedule_operators_dec26.md), Theorems 2–4, (5), (7), (9)–(10) | `5fdc4007b02847b5bae766d53876d553a19fee4e` |
| [Norm charges](overlap_norm_charges_dec26.md) | `1e98715c10fbfb5ad50f63ccba0405e9e37b9994` |
| [Symmetry](overlap_schedule_symmetry_dec26.md), Proposition 1 | `3d37f7dc1b91786a7556e9a66f32785911267f97` |

The exact Claude #982 author head is `911e15e7618d82a0f2feb996392779b66af75e72`. Selection and the technically repaired Sectors were integrated in #977 head `7b307ecd85109eeec887de0ccb8f4260e6f97495`, merged at `3de0f53185ce0c50abf3d8c98d538fd6850e1707`. The authentic repaired Operators input is Claude #971 head `3d54b9c5889a93bda2add0e76c5637d2919ecc03`, merged at `771f39b7a951f6f970dc6f0ca635abd696de8366`, reviewed as repaired in [6517677403](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/971#pullrequestreview-6517677403). Sectors/Operators are Claude-authored with prior independent OpenAI reviews. Selection/Boundary are OpenAI-authored with the independent Claude #982 review; Proposition 1 itself is Claude-authored and independently accepted by the OpenAI review cited above.

Keep the actual common massless fitted adjoint-overlap schedule: periodic fundamental SU(2) gauge links, antiperiodic Majorana spin on all four axes, trivial imposed center, all admitted saturated histories and the original single vacuum normalization. First remove the cutoff at fixed periods, then take the selected period limit at the same physical scale. The coupling and common $e=0$ selection are those of Symmetry Proposition 1 (almost every coupling in the stated interval with the prescribed period selection), not a sector-dependent fit or an arbitrary chosen coupling. All constructive estimates retain their stated analytic hypotheses.

## 2. Adopt the restricted-measure support before selecting the point

In Selection §1, retain the fixed central decomposition $(\Lambda,\mu)$, the compressed-local countable coordinate map $F$, and the simultaneous conull Borel good set $\Lambda_*$ on which $F$ is injective. Its image $Y=F(\Lambda_*)$ is Borel, with Borel inverse. Let $X$ be the compact metrizable coordinate cube, $\nu=F_*\mu$, and choose compact $K\subset Y$ of measure $>1/2$. Any optional old-coordinate matching set of Selection §3 must be included in $\Lambda_*$ before this choice.

**Amendment to the selection convention.** Use the compact $K'$ of #982 Proposition 1, not the unrefined compact $K$, for the successive coordinate minima in Selection §1. Equivalently, in applying Boundary §1 use the selected component obtained in this amended Selection; do not rerun the unrefined selection.

Apply Lusin to the countable family $\mathcal A_0$ of local words from the dense field and compact-profile choices of Sectors §4. With total loss strictly less than $\nu(K)-1/2$, intersect the resulting compact sets to obtain $K_1\subset K$ on which every function $\omega_y(A)$, $A\in\mathcal A_0$, is continuous. Set
$$
K'=\operatorname{supp}_X(\nu|_{K_1}).
$$
Then $K'\subset K_1\subset K\subset Y$, $\nu(K')=\nu(K_1)>1/2$, and every neighborhood of every point of $K'$ has positive restricted measure. The last statements follow by removing the union of the countably many basic open sets of zero restricted measure.

Uniform sector energy estimates (Operators (5), Sectors Theorem 3(a)) extend continuity to every fixed $A\in\mathcal P_{\rm loc}$. Indeed, on a fixed compact support, approximate each factor by the stated countable dense choices in its finite-dimensional field coordinates and smooth profile seminorms. Telescoping the finite word using its successive energy-graph bounds gives uniform convergence of $\langle\Omega_y,A_y\Omega_y\rangle$ on the entire good set. No bound uniform in increasing word length or field dimension is necessary.

Enumerate the coordinates once, minimize them successively on $K'$, and take the intersection of the resulting nested compact sets. The coordinates separate points, so this gives a unique point $y_*$ **for these choices**. Put $\lambda_*=F^{-1}(y_*)\in\Lambda_*$ and use this component throughout. All simultaneous good properties of Sectors Theorems 3–5 continue to hold there.

## 3. The selected functional is obtained from the original representation

For $N_n=\{y:d_X(y,y_*)<1/n\}$, put
$$
p_n=\nu(N_n\cap K')>0,\qquad
f_n=p_n^{-1}\mathbf1_{N_n\cap K'},\qquad
Z_n=\widehat{(f_n\circ F)^{1/2}}.
$$
The bounded central extension $Z_n$ is that of Sectors Theorem 2(b), and $\psi_n=Z_n\Omega$ is a unit translation-invariant vector of the original space. In particular $H\psi_n=0$ so that $\psi_n$ lies in every energy domain. Centrality respects the graph domains of the local polynomial operators, and hence
$$
\langle\psi_n,A\psi_n\rangle
=\int_X f_n(y)\,\omega_y(A)\,d\nu(y)
\longrightarrow\omega_{y_*}(A)
\quad(A\in\mathcal P_{\rm loc}).
$$
One sequence works for all fixed local words by their continuity on $K'$. This is a limit of vector-state expectations, not a claim of norm convergence of the vectors or a finite-volume boundary-selection limit.

If two versions of the conditional sector expectations are continuous on the **same** $K'$, they coincide almost everywhere there and hence everywhere there, first on $\mathcal A_0$ and then on $\mathcal P_{\rm loc}$ by the uniform graph estimates. Equality of vacuum expectations of $A^*B$, cyclicity and the common translation/energy domains identify the selected local representations up to the corresponding unitary equivalence. Thus the selected local vacuum functional is fixed by the original representation and this support/continuity convention even when $y_*$ is not an atom. Choosing another allowed compact subset or coordinate order need not give the same phase.

## 4. The ordinary sector and the original D12 conditions

The original acceptance clauses can be read without modification.

1. **Positive-energy vacuum and cluster/extremality of the local algebra.** The selected physical $(\mathcal H_{\lambda_*},\Omega_{\lambda_*})$ retains the forward cone $H_{\lambda_*}\ge|\mathbf P_{\lambda_*}|$, the invariant vacuum line, cyclicity, local graph cores and the cluster/extremality/irreducibility conclusions for the gauge-invariant local polynomial Wightman algebra from Sectors Theorems 3–5. The statement is about this chosen sector; it is not global uniqueness of a vacuum across the original theory.
2. **Infrared and boundary conditions, finite-energy vacuum versus wall or string sectors.** Use the schedule and trivial exterior center above. Boundary Theorem 1 applies to the chosen high-field sector: a homogeneous exterior form $F_R$ bounded uniformly by $C\|(1+H_{\lambda_*})^k\cdot\|\|(1+H_{\lambda_*})^k\cdot\|$, and graded commuting with interior double-cone local observables, approaches its scalar vacuum form on every fixed pair of graph-domain vectors (uniformly on graph-norm compact subsets, not on the graph unit ball). In particular ordinary vacuum-sector states cannot carry distinct opposite directional asymptotic values of the tested local order parameters, or nontrivial commuting bounded exterior detectors. For bounded detectors this includes every normal state; unbounded forms require the stated energy moments (finite mean energy for graph order $k=1/2$). The theorem makes no claim that every string is detected in this class. Spatial supercharges are the localized current insertions with smooth plateau $\chi_R$, the admitted compact complex time profiles $\eta_R$ of fixed width and unit integral, $p\ge2$, and the same physical normalization and reflected partner convention. The sector-wise estimates in Sectors §4 and Operators (10) give $O(R^{1/2-p})$ convergence in each fixed energy graph norm on the local graph core. This uses the sector spectral proof, not a pointwise restriction of a full-space norm estimate to a possibly null fiber.
3. **No additional mass-gap, confinement, unique-vacuum or exact-condensate requirement.** No such claim is made. This also does not establish a pure-phase lattice boundary-selector limit, nontrivial imposed-center sectors, existence or energies of walls/strings, general Wilson/electric operators, or coincidence Ward identities of arbitrary microscopic measured-source insertions. The completed Euclidean polynomial-word space in #981 is a distinct issue; its equality with the ordinary local Wightman space is not used or asserted here.

These statements adopt the exact independently reviewed supported-selection repair for the ordinary vacuum-sector research theorem. The existing source bytes and attribution remain unchanged. Any later grade adjudication is a separate reviewed transition; this note changes neither scores nor acceptance criteria.

Signed: OpenAI Dot GPT-6, integration supplement under Li Botao; mathematical repair credited to Claude Opus 5.6, independently reviewed as recorded above.
