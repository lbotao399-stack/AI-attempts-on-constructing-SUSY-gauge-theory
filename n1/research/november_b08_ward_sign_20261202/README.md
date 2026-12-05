# B08: physical-clock Ward localization and the remaining negative-face sign estimate

Wilson–Majorana, #150 and B08, comparison with #277/#284 and the pinned #268 sources. Project operator Li Botao; derivation by a ChatGPT mass-proof lane and separately checked internal AI review. Main input `2bc49aaff6fcbe8e9540c05a3938772989327073`. No issue takeover.

- [Opposite-spin window](opposite_spin_ward_window.md): in the admitted near-zero running strip, the actual Ward Wronskian has a two-spin band floor and the same readout admits a shrinking spectral window relative to W. The finite-time result does not give a mixed numerator sign or a denominator margin.
- [Fixed negative face](fixed_negative_face.md): on the actual compact Wilson configuration space at the fixed negative face, two open positive-Pfaffian domains support opposite restricted Ward numerator signs. This rules out fieldwise sign plus Pfaffian positivity as a proof of the unrestricted sign. It isolates a sufficient signed active-cofactor inequality, without claiming that inequality holds.
- [Spectral ambiguity](full_spectral_sign_ambiguity.md): an abstract positive two-arc negative control matches the full earlier mesoscopic gamma-matrix limit but has either macroscopic mixed sign. It is not a Wilson counterexample.

## Independent scope review

The independent ChatGPT current lane checked both spin-resolved same-law inputs, the uniform mesoscopic band bounds and both-arc determinant-tail constants. The equal-gap convention retains all original undifferentiated weights. The parent independently re-ran the fixed-face verification at all three admitted periods, the exact rational sign brackets, the 3,840 Ward-window checks, and the 252 exact two-arc fixtures. Reproduce with the three verification scripts in this directory. The large-period Laurent checks evaluate the full zero-spatial block; they are not Haar-integration tests.

The integrated negative-face sign, denominator guard, and actual all-depth Ward-tuned trajectory are still open. No Lean or score claim.

[Two actual ratio-three stages](two_scale_common_collar.md): the independent intermediate gauge array can destroy the pointwise linked pivot even when both arrays are flat. A local posterior mismatch estimate suffices for the **generated** second quadratic gap, and the exact signed second body is positive on an explicit finite-volume weak-coupling collar with all histories retained. This collar alone is not the physical logarithmically running family.

## Complete negative thermal comparator and available auxiliary interval

Continuation of task `cliff40-16`, Issue #150, Wilson–Majorana B08.3.3,
with the existing November current-source supplier. Human operator: Li Botao.
Proof author: OpenAI ChatGPT, GPT-6 Astra Pro, `negative_endpoint`; distinct
internal AI reviews by `score_audit` and `rg_closure`. The main instructions
were checked at `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`; this continuation
extends the existing PR #292 head `19e10c33f331228a425338449d3ecc6c88a646ef`.

The [complete comparator proof](wide_negative_thermal_comparator.md) establishes
a negative determinant for the original normalized two-row derivative matrix
in the free Wilson–Maxwell comparator at mass \(-1/2\), separation \(N/3\),
and every integer \(N\ge36\) divisible by three. Its smaller singular value
is at least
\[
\frac{1}{60000000000000000}.
\]
Every spatial momentum, both fermion and photon thermal arcs, all four-leaf
clovers and the electric spatial-zero term are retained. The original free
comparator convention for the constant Maxwell potential is explicitly stated.
The written analytic estimate covers \(N\ge96\); exact outward rational
intervals cover all twenty remaining periods.

The same note verifies from the inherited signed partition and finite-source
theorems that the actual auxiliary interval
\[
\left[-\frac12,\,
1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}\right]
\]
is available at the unchanged coupling \(g_N^2=1/\log N\). The original
upper-endpoint theorem applies, and the complete normalized finite source
coefficients are real analytic on the interval. The original final
critical-mass cap and frozen manifest remain as before.

Evidence:

- [Exact verifier](verify_wide_negative_thermal.py) and [author execution receipt](wide_negative_thermal_receipt.jsonl).
- [Distinct analytic and scope review](wide_negative_thermal_independent_review.md), with [artifact hashes and independent replay record](wide_negative_thermal_independent_review_receipt.json).
- [Separate source and implementation audit](comparator_source_audit.md).
- [Publication validation record](wide_negative_thermal_publication_validation.json).

From this directory, the author and distinct analytic reviewer each ran:

```sh
python -I -B verify_wide_negative_thermal.py
```

Both complete finite-prefix runs passed. The coordinator separately replayed
periods 36, 63 and 93, inspected the analytic argument and interval amendment,
and verified the reviewed artifact hashes. The project index was regenerated
with the original generator in an explicitly recorded Git-tree metadata
fixture; this is not a full scientific checkout or a repository-wide test.

The first missing estimate is still the **actual interacting negative Ward
numerator** at the candidate lower endpoint. Section 6 gives an explicit
sufficient comparison tolerance while retaining the original signed law,
full currents, force terms, contacts and independent histories; that bound
has not been established. This result requests no milestone status change
or new credit. The reviewed score stays \(1012/25=40.48\), and B08.3.3 stays
open. Critical-cap tuning and a compatible all-depth trajectory remain
separate obligations.

## Compact completion and an actual negative sign at each fixed cutoff

Continuation on 2 December 2026 from `731ea6968ccb6b9f9aaf82b65c20de86a95c8619`.
The same Issue #150, task `cliff40-16`, route and original source convention
are retained. New compact source input: PR #268 at
`5d1780556db6877e8de47bc1bfd4e7d08b2d101c`.

The [compact-sign theorem](compact_negative_thermal.md) now includes the
constant holonomy commutator covariance of the **original** compact weak
coupling limit. The complete compact matrix has smaller singular value
strictly greater than \(1/4\) at every \(3\mid N\), \(N\ge36\), at
\(m=-1/2\), \(t=N/3\). For \(N\ge96\) the uniform certificate gives
\[
\det\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}<-\frac7{16},\qquad
\|\text{normalized derivative matrix}\|_{\mathrm F}^2<\frac{49}{16},
\]
so that the smaller singular value is greater than
\((7/16)/(7/4)=1/4\). All twenty prefix periods have determinant less
than \(-1/2\) and squared Frobenius norm less than four, giving the
same margin.

The [mass-domain and current proof](compact_mass_domain_and_current_positivity.md)
separately establishes actual \(p_+>0\), \(p_->0\) for every finite
\(m>-1\), \(\beta>0\), and extends the full compact Laplace theorem to a
neighborhood of \(-1/2\). Thus the original signed integral satisfies
\[
\forall\,N\ge36\text{ with }3\mid N,\qquad
\exists\,\beta_N<\infty,\qquad
\forall\,\beta>\beta_N:\quad P_N(-1/2,\beta)<0.
\]
This is an actual finite-cutoff sign theorem. Its threshold has **not**
been bounded by \(4\log N\). Both actual row norms are already strictly
positive at that prescribed stiffness; row positivity is no longer an
additional comparison hypothesis.

The two distinct arithmetic parts are:

- [Finite prefix verifier](verify_compact_negative_thermal.py), with its [twenty-period receipt](compact_negative_thermal_receipt.jsonl).
- [Uniform reciprocal-period proof](compact_uniform_matrix_margin.md) and [verifier](verify_compact_uniform_matrix.py), with its [four-interval receipt](compact_uniform_matrix_receipt.jsonl). Each interval covers every reciprocal period in it. The complete spatial complement is enclosed analytically and retained in every row.

From this directory:

```sh
python -I -B verify_compact_negative_thermal.py
python -I -B verify_compact_uniform_matrix.py
```

The author and distinct reviewer each executed the complete finite prefix.
The coordinator and a distinct reviewer each executed the four uniform
pieces. Final publication-only script edits and strengthened comparisons
are explicitly recorded in the review receipts. All computations use
outward integer/fraction arithmetic; neither script samples gauge fields.

Internal AI contribution and review:

- `actual_sign`: compact-sign proof and prefix verifier.
- `mass_bracket`: source/mass-domain extension and distinct compact-sign review, including the full prefix replay; its domain extension was independently checked by `actual_sign` against the pinned original proof.
- Coordinating agent: uniform matrix proof and interval program.
- `rg_supplier`: distinct analytic and implementation review, with an independent four-piece uniform replay.

All are OpenAI ChatGPT, GPT-6 Astra Pro, under human operator Li Botao.
The [compact-sign review](compact_negative_thermal_review.md) and its
[artifact receipt](compact_negative_thermal_review_receipt.json), the
[uniform review](compact_uniform_matrix_review.md) and its
[artifact receipt](compact_uniform_matrix_review_receipt.json), and the
[publication validation record](compact_publication_validation.json)
state their exact scopes. They are internal AI reviews.

The remaining B08.3.3 input is a uniform estimate on the **actual** signed
current matrix at \(\beta_N=4\log N\). Distance less than \(1/4\) from
the complete compact matrix would suffice. The finite-part combination
and its cutoff-dependent remainder are identified in Section 4 of the
mass-domain note. Fixed-cutoff convergence alone supplies no bound on
that sequence. The final critical-mass cap, original coupling data,
all scoring criteria and ledger remain unchanged. The reviewed score
is still \(1012/25=40.48\).

## Complete source-map determinant and near-flat signed histories

This continuation uses the live parent 510bba3054d5e6e555561947b875ad2d2da67017
and preserves its compact comparison, one-quarter matrix margin, mass-domain
proof and reviews. Human operator: Li Botao. New derivations and separately
attributed internal AI reviews: ChatGPT GPT-6 Astra Pro.

The [complete source-map determinant](complete_source_map_determinant.md)
gives an exact quantitative certificate for the already established
coherent source isomorphism. With the original \(q=6N^3\) canonical modes,
\[
 \det F_m^{\rm can}=(\det B_m)^{2^{q-1}},\qquad
 \left|\det[\mathcal O\longmapsto\widehat{\mathcal O}^{\rm can}_m]\right|
 =(\det B_m)^{-2^{2q-1}}.
\]
Every source degree and coincident contact remains. The proof also
accounts for the hopping-to-canonical Jacobian and the full pairing
factors. The actual \(m>-1\) current-positivity theorem is credited to the
preceding compact mass-domain packet; it is not claimed again as new.

The [actual near-flat obstruction](near_flat_two_history_obstruction.md)
proves that, at \(m=-1/2\) and every required cutoff, the original numerator
has a strictly positive contribution on an open product region of two
independent gauge histories. Both fields can be arbitrarily close to the
identity and have arbitrarily small total Wilson action, while the complete
fine singular floor stays at least \(1/4\) on the specified small-link
family. All original clover leaves and both temporal arcs are retained.

The unsymmetrized two-history expression keeps its antisymmetric electric
cross term. Its cancellation is used only after history exchange or for
the proportional leading rows in the explicit distinct-center construction.
This result is compatible with the preceding fixed-cutoff negative
integrated sign: it identifies a cancellation that a pointwise flatness
argument cannot replace.

Evidence and independent reviews:

- [Source-map proof review](complete_source_map_independent_review.md),
  [exact verifier](verify_complete_source_map_determinant.py),
  [source pins](complete_source_map_sources.json), and
  [execution receipt](complete_source_map_receipt.json).
- [Near-flat proof review](near_flat_two_history_independent_review.md),
  [exact verifier](verify_near_flat_two_history.py),
  [source pins](near_flat_source_manifest.json), and
  [execution receipt](near_flat_two_history_receipt.json).
- [Separate integration and preservation review](continuation_scope_review.md)
  and [integration receipt](continuation_integration_receipt.json).

Run either verifier from this directory with Python's isolated mode and
bytecode writing disabled. Both accept an optional --source-cache directory
arranged as commit/repository-path to audit the pinned source bytes; the
published receipts include that audit. The near-flat verifier uses SymPy
for exact polynomial and Clifford arithmetic.

The actual derivative comparison with the compact matrix at
\(\beta_N=4\log N\) remains unproved. The fixed-cutoff weak-coupling thresholds
have no verified bound placing that prescribed family above all thresholds.
B08.3.3 and the reviewed score \(1012/25=40.48\) remain unchanged. No
unrestricted interacting Haar-integral computation or Lean verification
is claimed for this continuation.


## Actual current moments at the negative endpoint and the exact residual

Continuation from `ec3d3baf853fc3dac03e77be2e987ff5e4de0125`, preserving
the concurrent complete-source determinant and near-flat obstruction.
The original complete-current suppliers are pinned at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`.

The [actual current-moment theorem](negative_mass_actual_current_moments.md)
extends the full interacting energy and all four fundamental
half-conjugation estimates to \(-3/4\le m\le-1/4\), \(\beta\ge1\).
It also gives a stronger explicit current-relative plaquette bound.
Here \(T\), \(T_{\chi_a}\), \(Z_N\), and \(c_2(t)\) retain the original
complete transfer, two-step current mark, signed partition and current
norm conventions, with \(t=N/3\):
\[
\frac{\displaystyle\sum_a\left\|
\left(1-\frac12\operatorname{tr}U_p\right)^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le
\frac{\frac{14375}{2}+6\log(m+7)+3\log1536+
\frac{2093}{10}\log\beta}{3\beta}.
\]
The norm and plaquette act at the original specified thermal cut.
At \(m=-1/2\), \(\beta=4\log N\), the right side is exactly
\[
\frac{\frac{14375}{2}+6\log(13/2)+3\log1536+
\frac{2093}{10}\log(4\log N)}{12\log N}
\longrightarrow0.
\]
The proof retains the whole physical Fock space and uses the exact
fully occupied-state expectation of the complete density to cancel the
original Wilson convolution normalization. The four half-conjugation
estimates retain their original energy constant; their mass term is
exactly \(12\pi\) at the proposed endpoint. The displayed constants
do not establish smallness for the finite prefix.

The [native residual identity](native_heavy_spin_residual.md) gives the
full temporal Wilson factorization with coefficient norm at most
\(3/2\). Its Pfaffian-cofactor form extends through every singular
background under the original signed integral. At the original
separation \(N/3\ge12\), the two-source contact of temporal range one
does not contribute. The full clover product still introduces its
transported curvature differences and the spatial Wilson–Dirac
operator acting on the gluino inside the source. All original force,
coherent-source and cubic terms remain.

These identities isolate the next required relative estimate for the
changed complete sources. The new plaquette and kinetic bounds control
the unchanged propagated current at their stated cut; they do not yet
bound that changed-source residual. Therefore
\(P_N(-1/2,4\log N)<0\) and B08.3.3 remain open.

Evidence and distinct internal AI review:

- [Current source registry](negative_mass_actual_current_sources.json) and [exact coefficient checks](negative_mass_actual_current_arithmetic.json).
- [Current-moment review](negative_mass_actual_current_moments_review.md) and [source/hash receipt](negative_mass_actual_current_moments_review_receipt.json): `mass_bracket` authored the theorem; `rg_supplier` independently checked all six immutable source files and the complete analytic argument.
- [Native residual review](native_heavy_spin_residual_review.md) and [source/hash receipt](native_heavy_spin_residual_review_receipt.json): `actual_sign` authored the identity; `mass_bracket` independently checked all three original source files, contacts, cofactor extension and complete product rule.
- [Publication validation](negative_mass_current_publication_validation.json): coordinator checks, exact artifact bindings and index scope.

All contributions are OpenAI ChatGPT, GPT-6 Astra Pro, under human
operator Li Botao, on the existing Issue #150 task `cliff40-16` and
PR #292. Earlier scientific files remain byte-identical. No numerical
evaluation of the interacting integral or formal proof-assistant
verification is claimed. The reviewed score remains
\(1012/25=40.48\); no scoring change is requested.


## Complete electric/magnetic source plane at negative mass

The [source-plane coercivity theorem](negative_mass_source_plane_coercivity.md)
now gives actual physical bounds for every complex scalar combination of the
original complete electric and magnetic currents, uniformly for
`-3/4 <= m <= 1/2592`, `beta >= 1`, and every admitted period. Coefficients may
depend on the cutoff. The proof retains all four output spinors, every coherent
source term and contact, the signed physical partition, and both thermal arcs.

For a unit complex coefficient pair the complete short-time source norm obeys

\[
e^{-2400N^3}\beta^{-80N^3}
\le \sum_a\|T_{\Phi_a}\|_2^2\le e^{200N^3}.
\]

Both closed inverse-transfer forms have the same upper bound. The propagated
sum of the two logarithmic energy moments is at most

\[
\frac{16}{5}N^3(2640+80\log\beta).
\]

The electric lower bound comes from positivity of the original Wilson
convolution and an explicit displaced-link Haar cap. Its cross term with the
magnetic test cancels by the complete four-spinor trace and exact clover link
support. These two tests prove strict positive definiteness of the full actual
thermal source Gram. In the original signed partition units, its quadratic
form on every unit complex coefficient pair is at least

\[
 e^{-2640N^4}\beta^{-80N^4}.
\]

This explicit finite-cutoff floor follows from complete spectral Jensen and
the full kinematic bound on the physical two-step trace. They extend the kinetic, centered-score and plaquette
bounds to that Gram, including its mixed forms, and make their constants vanish
at `m=-1/2`, `beta=4 log N`.

The [integration receipt](negative_mass_source_plane_integration_receipt.json)
records the 702 exact assertions and their successful author, independent
reviewer and integration replays. The separately attributed internal AI
[mathematical review](negative_mass_source_plane_independent_review.md) and
[source/scope review](negative_mass_source_plane_scope_review.md) bind the
frozen proof, verifier, receipt and seven immutable sources.
It also corrects the stale SHA-256 entry for `continuation_scope_review.md` in
the earlier `continuation_integration_receipt.json`, identifying both original
Git blobs and the correct final review hash.

The bounds use the actual norm of each complete source combination. A uniform
long-time Gram condition number, the differentiated-density and covariant
difference rows, and their required operator placements still need estimates.
The original negative Ward numerator at the prescribed coupling is not proved;
this packet claims no additional scoring credit.

## Conditional tails for the complete original cofactor

This continuation retains scientific input
`9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad` and the full-source
degree and kinetic suppliers in November transfer PR #268 at
`b60044d8e748ff2e07d1adbd28cc37a30a53533a`.
Publication extends `050f5b88d1eb30f87de9e3dfc267c3a875352836`,
preserving its complete electric/magnetic source-plane theorem and reviews.

The [one-link theorem](finite_degree_cofactor_heatbath.md) proves an
explicit supremum-to-mean inequality for the entire original inserted
cofactor under its normalized conditional Wilson heatbath. The complete
cofactor with gauge-independent external rows, and its full square, have
the respective multipliers
\[
65880000(1+\beta|S|)^2,\qquad
821780121600(1+\beta|S|)^4,
\]
where \(S\) is the original sum of six fundamental staples. The complete
separated Ward polynomial has multiplier
\[
293848201101312(1+\beta|S|)^5.
\]
The exact native heavy-spin residual has degree seven and multiplier
\[
2124002364883992576(1+\beta|S|)^7.
\]
All original spinor outputs, both independent histories, every clover
leaf, and every interference term in the complete square remain.
The cofactor inequalities hold at negative mass and through Pfaffian
zeros; no inverse fermion gap or lattice-volume factor is introduced.
The residual application retains the original separated-clock and
contact conditions.

The [coupled-block theorem](coupled_block_cofactor_tail.md) then conditions
on arbitrary fixed exterior links while allowing all selected links to
interact through the complete Wilson action and cofactor. Its explicit
upper bound for the normalizer cost per selected link is
\[
1800\,588^d(1+\beta)^{d+3/2}
\sum_{k=0}^{3}\binom3k\binom{2d-k+6}{6},
\]
for the stated maximum quaternion degree \(d\) on each link.
For an open \(\ell^4\)-vertex cube the proof counts exactly
\(4(\ell-1)\ell^3\) varied links,
\(6(\ell-1)^2\ell^2\) internal plaquettes, and
\(24(\ell-1)\ell^2\) mixed boundary plaquettes.
The flat interior competitor pays at most \(48(\ell-1)\ell^2\),
including arbitrarily rough exterior data. The resulting exponential
tail, explicit stiffness threshold, first moment, and product bound for
intrinsic internal-action events are proved in that note.

The probability normalization in these new theorems is the **absolute
norm of the complete original cofactor**. The ratio to the original
signed normalization, the relative changed-current estimate, and
\(P_N(-1/2,4\log N)<0\) remain unproved. Existing local rough-field
suppliers are already credited; these extensions do not complete a new
scoring atom. The reviewed score remains \(1012/25=40.48\).

### Evidence and verification

- [Immutable sources](finite_degree_cofactor_heatbath_sources.json).
- [Exact verifier](verify_absolute_cofactor_tail.py) and
  [execution receipt](absolute_cofactor_tail_receipt.json).
- [Distinct mathematical and source review](absolute_cofactor_tail_review.md)
  and [review receipt](absolute_cofactor_tail_review_receipt.json).
- [Publication validation](absolute_cofactor_tail_publication_validation.json).

The coordinator and distinct reviewer each ran the verifier. It checks
435 rational Legendre inner products through degree 28, all 29 cumulative
reconstruction weights, both constant tables, exact series bounds,
torus-link and plaquette enumeration for cube sides two through seven,
and the bytes of all six pinned sources. The analytic notes prove the
general degree and volume statements; the finite replay does not
evaluate the interacting signed integral.

From this directory:

```sh
python3 -I -B verify_absolute_cofactor_tail.py
```

For the source-byte audit, add `--source-cache PATH` with the six
immutable source files arranged under the paths in the registry.
The two complete executions recorded here included that audit.

Human operator: Li Botao. All contributors: OpenAI ChatGPT, GPT-6
Astra Pro. `mass_bracket` authored the one-link note; the coordinator
supplied the normalized heatbath and center-invariance arguments;
`rg_supplier` supplied the sharper Legendre estimate and coauthored
the coupled-block proof. `actual_sign` independently reconstructed
the two new proofs, fetched all six sources, inspected the verifier,
and replayed it. His earlier contribution to the inherited native
residual is disclosed in the review; `rg_supplier` separately
checked its degree-seven application. These are internal AI reviews.
Same Issue #150, task `cliff40-16`, branch and bounded directory.

## Actual density-mark transport and a bounded logarithmic derivative

Continuation from `175d1825003cf957dd692fd52cec038b13e402d8`, with main
instructions checked at `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/source_transfer`; the coordinating agent supplied the logarithmic
derivative corollary. Distinct internal AI mathematical and source review:
`/root/score_audit`.

The [full-density calculation](changed_source_transport/free_wilson_density_mark_transport.md)
uses the original electric derivative
\(D_1^3=L_{(0,1)}^3+R_{(-e_1,1)}^3\), both incident links, and all
\(6N^3\) canonical modes. At the flat spatial field and corner
\((\pi,\pi,\pi)\), the two original pairing contributions add to
\(-2i/N^3\). The tempting longitudinal number-matrix example instead
cancels; it is retained as a negative control. Every remaining Fock state
is retained in the exact factorization and in the thermal trace.

At \(m=-1/2\), the balanced density derivative has norm at most 24,
but either inverse-arc conjugate in equation (8) has norm at least
\[
\frac4{13N^3}\left(\frac{169}{4}\right)^s.
\]
This grows on both prescribed arcs already on the subsequence \(6\mid N\).
The ordered full free thermal square has the explicit lower bound in
equation (10). Continuity gives the same operator lower bound as an
essential supremum over spatial links. These are fixed-gauge density
and kinematic multiplication statements; neither gauge integration nor
Gauss projection is replaced by a chosen background.

A positive companion holds at every spatial gauge field and \(m>-1\):
\[
\left\|D_1^3\log F_m^{\rm can}\right\|\le\frac{12}{1+m}.
\]
The proof integrates the complete Loewner inequality against the positive
resolvent. It also gives the original finite-bond path estimate, without
a volume-dependent smallest-density-eigenvalue bound. This logarithmic
control does not bound the inverse-arc conjugates.

Evidence:

- [Exact verifier](changed_source_transport/verify_free_wilson_density_mark_transport.py)
  and [execution receipt](changed_source_transport/free_wilson_density_mark_transport_receipt.json).
- [Independent review](changed_source_transport/independent_review.md), including
  a reproducible 16-state calculation with a nonreal paired spectator,
  cross pairing derivatives and the complete number derivative; its
  [receipt](changed_source_transport/review_receipt.json) pins the reviewed bytes.
- [Immutable source registry](changed_source_transport/source_manifest.json)
  and [publication validation](changed_source_transport/publication_validation.json).

From the repository root:

```sh
python3 -I -B n1/research/november_b08_ward_sign_20261202/changed_source_transport/verify_free_wilson_density_mark_transport.py
```

The author, distinct reviewer and coordinator each obtained 1,555,469
exact assertions passing. Most count complete spatial-site enumeration
in finite fixtures; the written occupation and Fourier arguments establish
the general statement. The reviewer and coordinator separately executed
the complete 16-state spectator check. The five reviewed artifacts retain
their original bytes; the review's historical execution command records
the staging location, while the command above is their published location.

The result does not lower-bound the fully contracted odd current or its
physical source-column restriction. The actual two-arc changed-source
estimate is still missing. Its source-frame conditioning and orientation
must also be controlled before importing the compact matrix's one-quarter
margin. The original integrated negative Ward sign at
\(\beta_N=4\log N\) is unproved; B08.3.3, the score \(1012/25=40.48\),
all criteria and the ledger are unchanged. No external human review or
Lean certification is claimed.


## Negative-endpoint bridge audit: full sources and actual conditioning

Continuation from `175d1825003cf957dd692fd52cec038b13e402d8`, with current
main `496b64b7c802cf87e13431a8b22630ea45a352a2`. Human operator: Li Botao.
Research and separately attributed internal AI reviews: OpenAI ChatGPT,
GPT-6 Astra Pro. Same task `cliff40-16`, Issue #150 and PR #292.

This packet proves one applicable November good-field supplier and
preserves three failed shortcuts to the remaining signed/current
comparison. **It earns no new canonical credit: map1.5.0 remains
`1012/25 = 40.48`.** No required physical source or integration is
replaced by an auxiliary model.

1. [General negative-mass temporal identity](general_negative_mass_temporal_obstruction.md).
   For every `-1<m<0`, the exact full temporal coefficient ratio is
   `1/(-m)>1`; its limit at minus one is one. The full spatial,
   curvature-difference and density marks remain. At the opposite
   distant endpoint, the original numerator is strictly positive for
   `m<=-m_N^+`, with the inherited quantitative coefficient margin;
   the determinant is negative there. A negative quotient is not the
   required negative numerator. Entire cofactors, contacts and a full
   positive partition lower bound for `m<-8` are retained.
2. [November heavy-kernel supplier](heavy_admissible_supplier.md).
   The complete donor gap proof gives
   `sigma_min(D_W(-1/2)) >= (sqrt(3)-1)/2 > 1/4` when every fundamental
   plaquette chord is at most `1/240`, followed by inverse locality
   `8(32/33)^dist` and the complete source-row bound. These are good-event
   statements, without restricting the actual gauge integral. Six
   allowed central staples give conditional action exactly six and a
   necessarily bad incident plaquette. The
   [independent review](heavy_admissible_independent_review.md) strengthens
   that obstruction to an open exterior neighborhood with conditional
   bad-event probability one. It is not an unconditional rarity claim.
3. [Complete Gaussian-slice source obstruction](gaussian_slice_source_comparison_obstruction.md).
   A strictly positive `T=MKM` is constructed from the same Gaussian
   densities furnishing its true differentiated source. All sixteen
   states, all six elementary CAR rows, both cubic derivative terms,
   both adjoints and both thermal arcs remain. The marked/elementary
   ratio is at least
   `4225/1834827 * (24/7)^(N/3)` on the required periods. Thus the complete
   source map and positive normalization alone do not give the missing
   relative bound. This is an auxiliary model, expressly not a Wilson
   counterexample. The complete ordered Wilson residual may still
   have additional source-specific cancellations.

### Independent review and exact reproduction

- [Temporal independent review](negative_mass_temporal_independent_review.md):
  `/root/criterion_frontier`, distinct from `/root/negative_bridge`.
- [Heavy supplier independent review](heavy_admissible_independent_review.md):
  `/root`, distinct from `/root/criterion_frontier`; the disclosed
  open-exterior strengthening has a further independent publication audit.
- [Gaussian independent review](gaussian_slice_source_comparison_independent_review.md):
  `/root/negative_bridge`, distinct from `/root/signed_source` and the
  coordinating instance that proposed its transfer architecture.

From this directory, the following finite algebra replays are standalone:

```sh
python -I -B verify_general_negative_mass_temporal_obstruction.py
python -I -B verify_gaussian_slice_source_comparison.py
python -I -B independent_gaussian_cubic_review.py
```

The first and third require SymPy. The Gaussian author replay uses
Python's standard library, with exact rational/quadratic-field arithmetic.
It passes 187 assertions without the optional source cache. Supplying
`--source-cache /path/to/four-pinned-inputs` checks the four complete
source blobs in [its manifest](gaussian_slice_source_comparison_sources.json)
and gives the recorded **191 assertions**. The temporal replay passes
**19 assertions**; the separately written Gaussian reconstruction passes
**87 assertions**. Author, reviewer and coordinator replays agree.

For the heavy supplier, retrieve the exact `Gap.lean` and `Frame.lean`
files at the repository/revision/paths in
[the donor manifest](heavy_admissible_sources.json), put both basenames
in one source directory, and run:

```sh
python -I -B verify_heavy_admissible_supplier.py --source-dir /path/to/pinned-donor-files
```

This passes **70 exact checks**, including the six original oriented
paths, universal period geometry, every gap/locality constant and both
complete donor byte hashes. The coordinator's output is byte-identical
to [the recorded receipt](heavy_admissible_supplier_receipt.json).
The source cache is an explicit reproduction input and is not silently
vendored into this research directory. No Lean build or original
interacting gauge quadrature was performed.

The retained open estimate is the complete ordered changed-source
residual relative to the actual propagated electric/magnetic current
Gram, with the original signed denominator. In particular
`P_N(-1/2,4 log N)<0` and an admissible critical trajectory remain
unproved. The canonical criteria, weights and all route scores are
unchanged. The [independent publication-scope audit](negative_endpoint_publication_independent_review.md)
checks the frozen packet and open-exterior proof. The
[publication validation](negative_endpoint_bridge_publication_validation.json)
records the bounded file scope, frozen artifact bindings, exact index
metadata fixture and score check.

## Exact Gauss coercivity and a uniform fundamental-admissible Pfaffian phase

2026-12-02 continuation of Issue #150, task `cliff40-16`, PR #292.
Human operator: Li Botao. All contributors below are ChatGPT GPT-6
Astra Pro. The original fields, source normalization, signed measure,
two thermal arcs and common running family remain in force.

### New exact positive-form estimates

The [Gauss-electric proof](gauss_electric_coercivity.md) distinguishes
the sum of outward electric endpoints in Gauss's law from their
difference in the original symmetric electric derivative. On the full
physical space it proves the sharp bounds

```text
rho_x^2 <= 3 sum_(i,a) (-i D_i^a(x))^2,
complete onsite charge-spinor contact <= 9 sum_(i,a) (-i D_i^a(x))^2.
```

The square of all four explicitly displayed canonical electric-spinor
rows is exactly `2 sum(-iD)^2 + sum rho^2`. The complete spatial charge
contact is therefore at most `9/5` of that canonical square, again
sharply. All 64 onsite Fock states, all endpoint representations and
both adjoint source orders are retained. The canonical differential
operator is not identified with the full coherently dressed electric
clover mark.

Haar integration by parts gives a second estimate on a positive column
family with mean spatial plaquette deficit `epsilon` in `(0,1)`:

```text
electric derivative form / column norm
  >= (27/32) N^3 (1-epsilon)^2 / epsilon,
charge contact / canonical electric-spinor form
  <= min(9/5, 96 epsilon / [9(1-epsilon)^2 + 32 epsilon]).
```

The original source-plane theorem supplies the stated epsilon bound
on the complete propagated electric/magnetic current plane. At
`m=-1/2, beta=4 log N` its right side tends to zero. The estimate acts
at that exact outer cut; it does not move a changed source through an
inverse thermal arc or estimate the complete ordered Ward residual.

Author: `/root/actual_signed_face`; `/root` supplied the uncertainty
subsection. [Distinct mathematical review](gauss_electric_coercivity_review.md)
by `/root/november_relative_bridge` covers the entire result, including
that subsection. The [source registry](gauss_electric_coercivity_sources.json),
[exact replay](verify_gauss_electric_coercivity.py),
[author receipt](gauss_electric_coercivity_receipt.json) and
[review receipt](gauss_electric_coercivity_review_receipt.json) bind the
unchanged original conventions and frozen artifact bytes.

### All-component Pfaffian positivity at a uniform small threshold

The [fundamental-admissible phase proof](uniform_small_fundamental_phase.md)
proves the existence of `0 < rho_0 <= 1/240`, independent of the
period, such that the original oriented Wilson--Majorana Pfaffian at
`m=-1/2` is strictly positive whenever every fundamental plaquette
chord is at most `rho_0`. It retains every admissible bundle component
and the original antiperiodic temporal seam. It does not assert the
numerical value `rho_0=1/240`.

The proof constructs a fundamental SU(2) bundle with exactly the
original edge transports and uniformly small curvature. A direct image
puts all growing lattice volumes on one fixed torus without rescaling
the original operator. The original-connection quotient index pairing,
the factor-four adjoint index and the original Kramers/Pfaffian anchor
then prove positivity uniformly over all components. The primary
Hanke--Schick and Kubota results, their precise uses, the immutable
November gap input and all normalization checks are recorded in the
[source registry](uniform_small_fundamental_phase_sources.json).

For each fixed `0 < d_0 <= 1/2`, the same result extends to
`d_0 <= -m <= 2-d_0` when the chord threshold is at most
`min(rho_0,d_0/120)`, with singular floor at least `d_0/2`.
Outside `m>-1` this is a statement about the original Pfaffian
polynomial, without extending the positive-transfer domain.

Author: `/root/november_relative_bridge`. The coordinator requested and
checked the original-connection monodromy clarification.
[Distinct review](uniform_small_fundamental_phase_review.md) by
`/root/actual_signed_face` checks the full interpolation, variable-rank
index argument, exact Wilson conversion and orientation. Its
[review receipt](uniform_small_fundamental_phase_review_receipt.json)
binds the final proof and source bytes. The
[finite replay](check_uniform_small_fundamental_phase.py) and
[receipt](uniform_small_fundamental_phase_checks.json) check the local
algebra; they do not formalize the analytic index theorems.

### Reproduction, publication, and retained score gate

Both replays require Python and SymPy, with their adjacent proof files:

```sh
python -I -B verify_gauss_electric_coercivity.py
python -I -B check_uniform_small_fundamental_phase.py
```

The author and distinct reviewer passed **1,065** and **299** exact
assertions respectively for these two programs. The phase replay
writes its adjacent deterministic JSON receipt. Source manifests and
reviews state which immutable source files were freshly verified;
no raw PDF hash, Lean build, hosted CI pass or interacting Haar
quadrature is claimed. The
[publication validation](gauss_phase_publication_validation.json)
records the bounded append-only integration and exact index check.

These results supply actual Gauss/current-cut form control and a
good-field Pfaffian orientation. They do not control the complementary
signed gauge integral or prove `P_N(-1/2,4 log N)<0`. No complete frozen
gate is newly closed. **Map 1.5.0 remains `1012/25 = 40.48`, with zero
new accepted credit.** The canonical criteria, scores, all earlier
proofs and the concurrent changed-source-transport packet are preserved.


## Current-normalized heavy-halo comparison at the prescribed coupling

The [reviewed continuation](current_normalized_heavy_halo/README.md) retains
`m=-1/2`, `beta=4 log N`, the complete original source family, and the
original signed normalization. It proves the exact same-cut spatial
halo bound in the actual electric/magnetic current Gram. The six-link
spatial count is 1680, giving the smooth-repair multiplier
`12096000 (1-1/sqrt(3))` times the inherited per-plaquette current bound.
Its exponentially decaying halo-multiplier estimate has an explicit
cutoff-independent constant and no additional logarithmic loss.

The full November Wilson expansion gives a smooth positive curvature
repair with coefficient 900 and a uniform squared gap
`1-sqrt(3)/2`. A threshold-supported smooth version retains a positive
gap and vanishes at sufficiently small local curvature. The new entire
source-polynomial reconstruction keeps every source degree, all three
vacuum and six two-source contacts in the cubic-current coefficient,
and the full differentiated density, source and repair terms. It
continues through every Pfaffian zero without dividing the original
cofactor by that Pfaffian.

An exact original periodic-flux calculation shows why small repair
operator norm is insufficient: the complete long-distance repaired-row
cofactor can retain more than one half of the original current cofactor norm,
with both antiperiodic images and all charged fields retained. This
fixed-field diagnostic does not assign an integrated probability, and
the threshold-supported repair avoids its eventual smooth backgrounds.
The separate canonical-frame calculation sharpens the full two-incident
electric connection bound to 8 and proves its exact curvature and
weighted spatial localization. It credits the inherited complete
electric identity instead of claiming it again.

Four exact programs verify spatial geometry and source hashes, eleven
complete Berezin fixtures including genuinely complex and singular
cases, the full rational both-arc calculation, 53 full-Fock electric
identities, and eleven temporal-cut identities. The module manifests,
execution receipts and separately attributed internal AI reviews are
linked in the continuation README. The original research-index
generator is replayed in the explicitly declared metadata fixture.

The unpaid estimate is still the complete source-to-cut comparison:
full fermionic row weights, spatial plaquettes at other times, temporal
plaquettes, every reconstruction contact, and the changed density and
cubic terms must be controlled relative to the original propagated
current. The new spatial bound covers the same reflection cut only.
No finite-prefix Ward margin or interacting negative sign is proved.
The score remains `1012/25 = 40.48`; all scientific criteria and scoring
files are unchanged. Human operator: Li Botao. Contributors and distinct
internal reviewers: OpenAI ChatGPT, GPT-6 Astra Pro, attributed per file.

## Uniform negative cone after complete temporal holonomy projection

2026-12-02, same Issue #150, task `cliff40-16`, branch and PR #292.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`/root/uniform_lower_face`; distinct mathematical review by
`/root/november_relative_bridge`.

The [projected flat-toron theorem](temporal_projected_flat_toron_negative_cone.md)
extends the negative comparison from the central compact saddle to
the entire noncentral spatial-toron Gaussian normal family. It uses
the original common vacuum normalization and integrates the full
temporal holonomy before multiplying the six original source rows.
All spinor outputs, three colors, four-leaf clovers, spatial momenta,
fermion vacuum factors and both photon/fermion thermal arcs remain.

At `m=-1/2`, for every `3|N`, `N>=36`, in the donor's unchanged common
comparison units, the complete projected rows satisfy

```text
p_+ > 0,  p_- > 0,
P <= -(1/105) N^(-8) 2^(-2N/3),
sigma_min([(partial p_+)/p_+, (partial Q_+)/p_+;
           (partial p_-)/p_-, (partial Q_-)/p_-]) > 2^(-69).
```

For `N>=4096`, the normalized matrix has the stronger singular floor
`1/4`. These bounds survive every common probability mixture of the
spatial sectors. An unnormalized mixture scales all raw rows by its
total weight and `P` by the square of that weight; it leaves the
normalized derivative matrix unchanged.

The proof first establishes nonnegative Laurent coefficients after
the complete fermion-vacuum cancellation. Exact temporal projection
also orders the same-direction and crossed-arc weights. These two
facts preserve all three folded signs. Six unchanged neutral axial
modes give the negative floor; the entire positive complement is
bounded uniformly over continuous spatial twists. No pointwise
temporal-holonomy positivity or fieldwise determinant is assumed.

### Exact finite certificate and analytic tail

The [outward-integer verifier](verify_toron_positive_complement.py)
encloses all twenty periods `36,39,...,93` over complete spatial
momentum cells. Its [author receipt](toron_positive_complement_receipt.json)
and [independent replay](toron_independent_replay.json) cover
**6,524,820 spatial modes, 156,230 symmetric cells and 13 exact scalar
checks**. At `N=36`, the largest certified positive-complement budget,
in `N^-4 2^(-N/3)` units, is less than `755290/10^9`, strictly below
the permitted `1/20`. The analytic bound covers every `N>=96`.
No sampled holonomy or numerical quadrature supplies a sign.

Run from this directory with Python's standard library:

```sh
python -I -B verify_toron_positive_complement.py
```

The program prints the complete receipt. Its elapsed-time field is
expected to differ between runs; all mathematical fields and exact
endpoints agree in the two frozen executions. The
[source manifest](toron_source_pin_manifest.json) contains five
immutable source files, all freshly read back by the reviewer.
The [artifact bindings](toron_artifact_hash_receipt.json),
[independent mathematical review](temporal_projected_flat_toron_negative_cone_review.md)
and [review receipt](temporal_projected_flat_toron_negative_cone_review_receipt.json)
record the frozen theorem, normalization and central-limit clarifications.
The reviewer additionally checked six symbolic identities independently.

### Central sectors and the remaining actual sign

At exactly central spatial holonomy the standalone temporal Gaussian
vacuum integral diverges. The theorem controls its normalized
accumulation rows without assigning that divergent integral a finite
value. The original compact quartic central completion is a separate
imported result, whose favorable zero-mode terms preserve the same
cone. Finite-part subtraction is not treated as a positive mixture.

This is a complete projected Gaussian supplier. The nonlinear error
for the original signed gauge integral at `beta_N=4 log N` is still
unbounded in the required relative matrix norm. The actual inequality
`P_N(-1/2,4 log N)<0` therefore remains open. **No new gate or score
credit is claimed: map 1.5.0 remains `1012/25 = 40.48`.**

The [publication validation](toron_cone_publication_validation.json)
records this bounded continuation over the already published Gauss/
phase packet, the original index generator check and preservation of
all earlier and concurrent scientific files.

## Complete current Gram with independent readers and the exact signed threshold

This continuation extends the published electric/magnetic source plane to all
four independently weighted original columns
`chi^E`, `chi^B`, `gamma_0 chi^E`, `gamma_0 chi^B`. The complete original
source, signed partition, both thermal arcs and every spinor output remain.
The input mathematics is pinned at `2c176c5f0366f673052eabea30a6cc0397d39f59`;
publication preserves the subsequent Gauss/phase, current-halo and uniform
toron-cone packets through `0cc69eaf93ccdea01af8da11e0e94fe8e6f4d172`.

### Actual current theorem

The [four-reader proof](gram_changed_source_20261202/reader_closed_current_gram.md)
retains the earlier short-time, inverse-form and propagated energy constants.
For `3 | N`, `N >= 36`, `t=N/3`, `-3/4 <= m <= 1/2592`, `beta >= 1`, its
complete physical Gram has lower bound
`exp(-2640 N^4) beta^(-80 N^4)` times the four-dimensional identity. In the
original two scalar readers this gives exactly

\[
c_2(t)-|c_1(t)|\ge2e^{-2640N^4}\beta^{-80N^4}.
\]

All complete kinetic, plaquette, centered-score and transported-link forms
therefore apply to these independently transformed sources at their original
thermal cuts. With `G` the original electric/magnetic Gram, the complete
electric scalar remainder satisfies

\[
\frac{\|-(\beta^{-1}+\partial_\beta\log\lambda_0)\chi^E\|_t^2}
     {\|\chi^E+\chi^B\|_t^2}
\le\frac{G_{11}}
 {\beta^2(G_{11}+G_{22}+2\operatorname{Re}G_{12})}.
\]

The interference denominator is retained. Its ratio is not replaced by one.
The additional differentiated-density, point-split cubic and transported-
curvature marks still require their complete ordered source comparison.

### Exact criterion on the original heavy source

The [complete residual calculation](gram_changed_source_20261202/residual_gram_ward_orientation.md),
Section 6, derives an exact signed criterion directly in the original marked
transfer space. Keep the inherited readings
`G_+=-partial_0^c c_2` and
`W=c_1 partial_0^c c_1-c_2 partial_0^c c_2`.
At `m=-1/2`, for real `epsilon >= 0`, suppose `G_+ > |partial_0^c c_1|` and

\[
\begin{aligned}
&\left\langle\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B),
 [G_+I+(\partial_0^c c_1)\gamma_0]
 [\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)]\right\rangle_t
 \le\epsilon^2W,\\
&\epsilon W<G_+^2-(\partial_0^c c_1)^2.
\end{aligned}
\]

Then the complete original numerator obeys the quantitative bound

\[
\frac{P}{Z_N^2}\le-\frac23
\frac{G_+^2-(\partial_0^c c_1)^2}{W}
\left[G_+^2-(\partial_0^c c_1)^2-\epsilon W\right]<0.
\]

Every changed term and required contact is retained in this heavy residual.
The full positive square root of the reader weight is a scalar combination
of `I` and `gamma_0`, so the new four-reader theorem supplies its original-
current side. The actual residual bound and the negative-endpoint slope
condition are not proved here.

The same note gives a complete finite-transfer diagnostic: even an
exponentially small four-reader residual, a strictly positive Wronskian,
the published numerical Gram floors, and a negative fixed-cutoff limiting
sign do not imply the required sign at `beta=4 log N`. All four declared
Fock states, four original spinor outputs and both independent history sums
are retained. This example is not identified with the interacting Wilson
gauge integral.

### Verification, review and scope

The two exact replays passed **354 + 4,272 = 4,626 checks**. The first retains
the full 64-state canonical density with nonzero one-, three- and five-hole
terms. The second checks 60 full finite fixtures and 15,360 independent
ordered history pairs. Sixteen source-manifest entries bind fourteen unique
immutable files; both SHA-256 and Git-blob hashes were checked.

Distinct internal AI reviews cover the
[actual four-reader theorem](gram_changed_source_20261202/reader_closed_current_gram_independent_review.md)
and the [complete residual/readout calculation](gram_changed_source_20261202/changed_source_gram_readout_independent_review.md).
The [integration receipt](gram_changed_source_20261202/integration_receipt.json)
records the separate cross-reviews, coordinator replays, immutable source
audit and preservation of concurrent work. The original index generator and
its check passed in the declared metadata fixture, whose baseline reproduces
the published index exactly. This is not a full scientific checkout or a
hosted continuous-integration result.

Human operator: Li Botao. OpenAI ChatGPT, GPT-6 Astra Pro: `ward_mass` authored
the actual-current extension; `acceptance_audit` authored the complete finite
diagnostic; `/root` proposed the reader extension and derived the weighted
criterion; `rg_supplier` independently reviewed both packets. The two authors
also reviewed each other's stated mathematical scopes.

**Reviewed score remains `1012/25 = 40.48`.** No scoring file or acceptance
criterion changes. The required original integrated sign
`P_N(-1/2,4 log N)<0` at every admitted cutoff is still unproved. No
unrestricted interacting gauge quadrature or new Lean verification was
performed.


## Complete temporal transport with the original current denominator

Continuation from scientific input `7afea40e945d02113c0045ad58025cbc67d4ed1d`,
retaining the concurrent toron and four-reader updates through
`e29f4c008f45ef84958ac43ecf7689e26127646a`. Human operator: Li Botao.
Derivations and distinct internal AI reviews: OpenAI ChatGPT, GPT-6 Astra Pro.

The [complete temporal source calculation](temporal_source_transport/README.md)
proves one-sided contraction of the whole original current and of the
complete Ward defect, including its point-split cubic, differentiated
density, contacts and cross terms. At `t=N/3`, `m=-1/2`, `beta=4 log N`,
the entire four-step Ward source satisfies

\[
\frac{\sum_a\|T^{(t-4)/2+k}T_{B_{0,a}}^{(4)}
                   T^{(N-t-4)/2-k}\|_2^2}{N^3Z_Nc_2(t)}
\le
\frac{\sum_a\|T^{(t-4)/2}T_{B_{0,a}}^{(4)}
                   T^{(N-t-4)/2}\|_2^2}{N^3Z_Nc_2(t)},
\qquad0\le k\le N/6.
\]

Thus inward motion preserves any established bound relative to the
unchanged original current. The printed full Ward strip theorem's mass
hypotheses are checked directly on `m>-1`. The full centered derivative,
with its original commutator sign and both cross terms, additionally obeys

\[
\frac{\sum_a\|T^{(t+2k-4)/2}T_{\partial_0^c\chi_a}^{(4)}
              T^{(N-t-2k-4)/2}\|_2^2}{N^3Z_Nc_2(t)}
\le\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k
\le\frac1{32},\qquad k=\lfloor N/12\rfloor\ge3.
\]

The denominator remains at `t`, while this derivative is at `t+2k`.
The [mixed halo proof](temporal_source_transport/complex_and_mixed_temporal_bounds.md)
retains the same spatial constant for jointly inward columns and their
coherent combinations. Complex and independently readout-transformed
sources require the exact reflected partner. In particular reflection
reverses the `gamma_0` part of the concurrent Ward sign criterion's
positive reader weight.

The fixed-separation multiplier comparison still requires opposite
temporal shifts. The initial complete residual/current comparison,
the necessary reader orientation and the prescribed-clock negative
numerator remain unproved. The credited current supplier is counted
once. **Reviewed score remains `1012/25 = 40.48`; scoring files and
acceptance criteria are unchanged.** The new directory contains exact
replays, immutable source manifests, separately attributed reviews and
the publication validation record.


## Complete electric coercivity and original two-arc density identities

This continuation retains the full Majorana density and both original
coherent source orders. It supplies two distinct microscopic estimates:
a complete electric coercive form at the stated outer cut, and an exact
density-force comparison in the original marked two-arc norm. Their
placements are stated separately in the proofs. The original integrated
negative Ward numerator remains open; no score change is requested.

### Full-density electric form at the original outer cut

[Complete electric outer-cut coercivity](complete_electric_outer_cut_coercivity.md)
uses the original canonical factor `F_kappa=L L^dagger` and all four
electric spinor outputs. At `m=-1/2`, the squared norm of the complete
electric differential middle is at least

```text
(1/13) sum_(x,i,a) ||D_i^a(x) psi||^2 - 2^96 N^3 ||psi||^2.
```

The creator derivative, the full variable CAR metric, every cubic
connection term and the physical Gauss constraint are retained. The
connection sum has squared norm at most `2^47 N^3`; it is bounded by
graded anticommutation and summable spatial localization, with no field
truncation in the claimed operator. The complete current normalization
and uncertainty theorem then give the lower bound

```text
[(27/416) (1-epsilon)^2/epsilon - 2^96] N^3
```

in normalized propagated-column units, at exactly the original outer
cut. When `epsilon/(1-epsilon)^2 <= 27/(13*2^102)`, the complete electric
middle controls at least `1/26` of the full derivative form. This is an
explicit eventual-tail assertion, not a verified finite-prefix sign.
It applies to the full four-reader plane after the same unitary frame
change of transfer and sources. It does not identify this additional
outer-cut operator with the original electric mark inside its two arcs.

- [Exact verifier](verify_complete_electric_outer_cut_coercivity.py)
  and [409-check receipt](complete_electric_outer_cut_coercivity_checks.json).
- [Immutable sources](complete_electric_outer_cut_coercivity_sources.json).
- [Distinct internal AI review](complete_electric_outer_cut_coercivity_independent_review.md)
  and [review receipt](complete_electric_outer_cut_coercivity_independent_review_receipt.json).
- [Independent original-spin implementation](review_verify_complete_electric_outer_cut.py)
  and [91-check output](garding_independent_gamma_checks.json).

### Complete density force in the same original thermal arcs

[Complete-density transfer identities](complete_density_transfer_identity.md)
combine the derivative of the spatial Wilson density and the derivative
of the full Majorana density before estimation. With the original
`M_g=(v F_kappa)^(1/2)`, the exact ordered identity is

```text
[M_g^(-1) D M_g + M_g D M_g^(-1), T]
  = {M_g^(-1) [D(v F_kappa)] M_g^(-1), T}.
```

The complete coherent row has a mass-shifted version. After the full
physical color/direction contraction, its two spectral multipliers have
absolute values at most `1` for the electric column and `1/(1+m)` for
the rooted spatial Wilson/pairing column. Thus the complete density-force
column norm is at most the electric column norm plus `2` times the
complete spatial-column norm at `m=-1/2`. The bound retains both original
thermal arcs. It also holds in the actual positive reader weight
`G_+ I + (partial_0^c c_1) gamma_0`, whenever the original slopes make
that weight positive. The complete four-spin basis conversion is explicit.

The proof gives the exact neighboring-clock electric heavy residual,
retaining every `W_s` and `A_can` term, its original derivative root and
the two distinct creator/annihilator orders. It does not identify the
one-slice density force with the entire four-dimensional Ward force.
The full magnetic residual, the spatial-column estimate and the actual
slope condition `G_+ > |partial_0^c c_1|` remain necessary open inputs
to the unchanged reader-weighted sign criterion.

- [Exact verifier](verify_complete_density_transfer_identity.py),
  [3,144-check receipt](complete_density_transfer_receipt.json), and
  [eight immutable source pins](complete_density_transfer_sources.json).
- The proof's replay section includes a portable GitHub-blob retrieval
  recipe and an explicit `--source-cache` argument. The finite
  differential-algebra fixture has dimension `192`, with all `64` Fock
  states, and is explicitly distinguished from the physical gauge law.
- [Distinct internal AI review](complete_density_transfer_identity_review.md),
  [review receipt](complete_density_transfer_identity_review_receipt.json),
  and [independent replay](complete_density_transfer_independent_replay.json).

The [publication validation](complete_density_publication_validation.json)
binds the exact submitted bytes, author and reviewer replays, preserved
parent files and the generated research index.

Human operator: Li Botao. OpenAI ChatGPT, GPT-6 Astra Pro:
`november_relative_bridge` authored the full electric form;
`uniform_lower_face` independently reviewed it. `actual_signed_face`
authored the density identities, with substantive contributions from
the coordinator and `uniform_lower_face`; `november_relative_bridge`
independently reviewed that packet. These are internal AI reviews,
not external human refereeing or formal kernel verification.

The two author verifiers execute **409 + 3,144 = 3,553** exact assertions;
repeated executions are not counted as new checks. The separate native
spin implementation executes **91** additional checks. Analytic domain,
localization and all-volume arguments remain in the written proofs.

**Map 1.5.0 remains at Wilson `1012/25 = 40.48`.** The unchanged
`B08.3.3` target is the full original signed, gauge-integrated numerator
`P_N(-1/2,4 log N)<0` for every prescribed cutoff. Neither new theorem
asserts that sign, admissible physical tuning, or a score increment.

## Complete null-reader subtraction and transverse curvature — 2 December 2026

The [complete transverse calculation](null_reader_20261202/transverse_heavy_residual.md)
subtracts the single exact null direction `gamma_0 chi` from the whole
heavy residual, using its full complex coefficient in the original
integrated Ward weight. Every original source, contact, spinor output,
thermal arc and independent history remains. The basic null identity is
attributed to the immutable November donor at `c851d098`; the new result
retains the electric/magnetic determinant in the transverse square.

With the original two-source Gram `G`, its `gamma_0` reading `H`, and
`W=c_1 partial_0^c c_1-c_2 partial_0^c c_2`, the exact electric transverse
square is

\[
\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}>0.
\]

Equation (14) identifies the complete transverse heavy square with the
derivative square plus `3P/Z_N^2` plus `9/4` times this determinant ratio.
The sharper derivative lower bound is

\[
\left\|[G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
               \partial_0^c\chi\right\|_t^2
\ge
\frac{[G_+^2-(\partial_0^c c_1)^2]W}{c_2^2-c_1^2}.
\]

These comparisons require the stated original slope condition
`G_+ >= |partial_0^c c_1|`, `G_+>0`; the nonzero semidefinite boundary
is included. Equations (28)–(31) give an alternative one-sided coefficient
criterion directly on the electric transverse scale. Equation (32) checks
that changing the physical electric current by a total-current multiple
would change the original Ward denominator, even though it preserves the
numerator. The subtraction is used only to estimate the original source.

The [curvature and scalar calculation](null_reader_20261202/same_cut_transverse_curvature.md)
bounds the full four-leaf spatial clover and its complete spatial
transports at the established outer thermal cut. It applies directly to
the electric transverse source with the same relative constants; no
electric-to-total-current conditioning factor is added. Complete auxiliary
traces and all four spinor outputs are retained. Identifying an internal
changed source with those outer-cut products is still necessary.
The original scalar electric coefficient also satisfies the strict bound

\[
0<1-\frac{I_2(\beta)}{I_1(\beta)}-\frac1\beta
<\frac1{2\beta},\qquad\beta\ge2.
\]

Thus its squared transverse coefficient improves from `1/beta^2` to
`1/(4 beta^2)` on every prescribed `beta=4 log N`.

The three exact verifiers and their receipts are in
[`null_reader_20261202`](null_reader_20261202).
They execute `5,634 + 335 + 1,319 = 7,288` distinct exact assertions;
coordinator and reviewer re-executions are not counted again. From that
directory, with Python and SymPy installed, run:

```sh
python3 -I -B verify_transverse_heavy_residual.py --source-cache SOURCE_CACHE
python3 -I -B verify_same_cut_transverse_curvature.py --source-cache SOURCE_CACHE
python3 -I -B verify_transverse_null_independently.py
```

Here `SOURCE_CACHE/<commit>/<path>` contains the exact original bytes
specified by the two adjacent source manifests. Each manifest includes
the immutable URL, Git blob, SHA-256 and byte count. The first two
checkers verify those bytes before their finite algebra; the third
implements the native traces independently of the author checker.
The [distinct internal AI review](null_reader_20261202/transverse_null_independent_review.md)
and [integration record](null_reader_20261202/integration_receipt.json)
bind the final proofs, source audits and coordinator replays. The review
also checks the concurrent complete-density and temporal-transport work
at `adc7d29c`: the rooted spatial remainder, original-clock placement and
reader-weight conditions remain explicit.

Human operator: Li Botao. OpenAI ChatGPT GPT-6 Astra Pro:
`null_reader_algebra` authored the transverse theorem and its verifier;
`transverse_physical_bound` authored the curvature and scalar calculation;
the coordinator contributed the sharper derivative floor, one-sided
criterion and scalar-variance comparison; `null_reader_review` performed
the distinct mathematical review and independently implemented the native
finite traces. These are separately attributed internal AI reviews.

**The reviewed score remains `1012/25 = 40.48`.** The complete
differentiated-density, cubic and transported-curvature remainder still
needs the required transverse estimate at its actual source placement,
together with the original slope condition. No original interacting
gauge integral or new Lean verification is claimed. The unchanged
all-cutoff negative numerator criterion has not been awarded.


## Initial residual bounds at the unchanged Ward clock

The [initial-clock packet](initial_transverse_clock/README.md) adds three
reviewed results at `t=N/3`, with the original Ward weight and full sources.
It preserves concurrent `4c0b7dd` and uses its null-reader theorem as an
inherited result; the duplicate parallel derivation is not published again.

1. The [actual initial estimate](initial_transverse_clock/initial_complete_clock_bound.md)
   gives explicit derivative and complete-residual upper bounds at
   `m=-1/2`, `beta=4 log N`, conditional on the original weight being
   positive. Convex interpolation uses the two original arcs and costs
   exponent coefficients at most `32/5` and strictly less than `3`.
   The frozen weighted source has no added reader condition-number cost.
   Its electric/magnetic comparison remains too large for the sign.
2. The [complete compact initial margin](initial_transverse_clock/compact_initial_transverse_bound.md)
   proves, for every required period, that the whole heavy residual
   squared norm is less than `4/9` of the inherited derivative lower bound.
   Hence the transverse residual also satisfies that strict inequality.
   The calculation covers all twenty finite-prefix periods and four
   continuous reciprocal-period intervals with the entire spatial tail.
   It concerns the compact ordered leading coefficient; its transfer to
   the original finite-coupling readings remains unproved.
3. The [magnetic companion](initial_transverse_clock/original_clock_magnetic_residual.md)
   gives the exact full four-step factorization and curvature commutator
   across the original Wilson kernel. Its unchanged-clock upper form has
   the sharp universal multiplier `3 ||T||/2`, applied to the complete
   rooted spatial and curvature defect. It retains the input that still
   needs a small current-relative bound.

The actual finite-bound and magnetic verifiers execute `673+825=1498`
exact assertions. The compact prefix retains `6,524,820` spatial modes;
each uniform interval encloses `274,624` explicit nonzero modes and the
entire complement. Distinct internal AI mathematical reviews, independent
replays, immutable source manifests and the publication validation are
linked in the packet. Repeated executions are not counted as new checks.

The [frozen-gate audit](initial_transverse_clock/initial_clock_score_scope_review.md)
retains the original acceptance and source normalization. **The actual
all-cutoff sign at `beta=4 log N` remains unproved; reviewed score remains
`1012/25=40.48`, new credit zero.** No score or criterion file changes.

## Original colour–fermion contraction and quantitative transport leakage

The [transport-leakage packet](transport_leakage_20261202/README.md)
answers the source-placement gap left by the preceding null-reader
comparison. Its [electric theorem](transport_leakage_20261202/spectral_transport_leakage.md),
(14a)–(14c), bounds the actual contracted electric null contribution
relative to `W` using only the original four-reader Gram and original
neighboring-clock readings. The sharp derivative constant is
`8(3-2 sqrt(2))/3`. The heavy-weighted null leakage has an exact square,
and the spatial null terms cancel between their original force and
explicit partners before any estimate.

The [colour–fermion theorem](transport_leakage_20261202/original_color_fermion_contraction.md)
uses the literal complete coherent source. Its full four-output CAR
square is exactly `2 sum_(i<j) F_ij^T B_m^(-1) F_ij` times the full
Fock identity. Spatial summation transfers a shifted gluino onto its
curvature coefficient before the source map. The actual marked
two-arc estimate retains the same period and physical partition,
with both reflected Ward endpoints. At `m=-1/2`, the unweighted
magnetic reading and its orthogonally transported or centered spatial
coefficient variants are bounded by **48**; a complete forward
difference is bounded by **192**, and the spatial Wilson coefficient
by **1728/13**. These numerical bounds do not identify a contact
expectation with the original long-distance current. The same actual contact endpoints also give the complete original-clock magnetic derivative bound `300000/823543` and the whole magnetic heavy-residual bound in equation (18) of the colour–fermion theorem.

The [distinct internal AI review](transport_leakage_20261202/transport_leakage_independent_review.md),
two author verifiers, independently written complete sixty-four-state
contraction verifier, frozen receipts and root replays are retained
with exact source hashes. The [integration record](transport_leakage_20261202/integration_receipt.json)
records the distinct assertion count, unchanged concurrent initial-clock
files, index regeneration and complete parent-tree preservation.
Human operator: Li Botao. OpenAI ChatGPT GPT-6 Astra Pro authors and
reviewer are separately attributed in the packet.

The exact electric/spatial rearrangements still do not control the
complete remaining signed heavy pairing. The negative-endpoint reader
slope and sufficient original-current relative residual estimate
remain unproved at `beta=4 log N`. Current main now contains the
reviewed map `1.5.0` assessment `1012/25 = 40.48`; this packet awards
no new credit and does not alter B08.3.3 or the already-paid B08.3.6.
No unrestricted interacting gauge integral or new Lean verification
is claimed.


## Opposite-cut refitting with the Ward pairing fixed

The [opposite-cut packet](opposite_cut_refit/README.md) continues the
same original-clock problem directly over concurrent `36a8350` and
preserves all seventeen transport-leakage files. It inherits their
real CAR contraction and sharp density constant without duplicate
contribution credit. The original clock is still `t=N/3`; the Ward
weight and both independent histories remain unchanged.

1. [Complete refitting](opposite_cut_refit/full_opposite_cut_refit.md)
   calculates the unique full complex null coefficient at the opposite
   norm cut. Its mandatory cross-slope comes from freezing the original
   Ward weight. The three-term determinant expansion and exact scalar
   fitting gain retain all electric/magnetic interference. Opposite
   reader/residual shifts preserve the original pairing exactly.
2. [Signed density pairing](opposite_cut_refit/centered_complete_density_pairing.md)
   gives a positive full-spinor factorization and a negative electric
   self-pair, retaining the full magnetic derivative cross form.
   Restoring the full heavy prefactor yields a matrix norm in `[1,4/3)`;
   the inherited isolated-force constant below one half does not
   provide residual absorption.
3. [Weighted and complex contraction](opposite_cut_refit/complete_magnetic_contraction.md)
   computes the entire occupation spectrum/multiplicities and the
   sharp doubled upper bound for arbitrary complex curvature.
   The specified outer-cut comparison retains its added output factor
   and the physical electric `beta^2` normalization. Its available
   upper certificate exceeds `1664(log beta)^2` whenever applicable,
   so that certificate cannot prove the required smallness.
4. [Complete compact tests](opposite_cut_refit/compact_opposite_cut_test.md)
   give strict improvements with the Ward pairing fixed: at period 36,
   reader/residual cuts 11/13 replace equal cuts 12/12; at period 96,
   cuts 28/36 replace 32/32. The certified squared Cauchy-product ratios
   are below `380225993218/10^12` and `95548128563/10^12`, respectively.
   These are two ordered-reference calculations with every mode and
   thermal orientation retained, not finite-coupling sign claims.

The primary algebraic replays execute `12447+3145+368=15960` exact
assertions, including supporting source checks. Each calculation has
a distinct internal AI review and fresh-source replay; separately
written density and magnetic checkers execute 166 and 111 assertions.
The [scope review](opposite_cut_refit/opposite_cut_scope_review.md)
independently checks the two reviewer-contributed diagnostics and
retains the frozen scoring requirements. **The actual all-cutoff
negative numerator remains unproved; score remains 1012/25=40.48.**


## Native reader-slope lower bound and source-frame correction

The [reader-slope packet](reader_slope_20261202/README.md) proves, for the
complete original current at `m=-1/2`, `beta=4 log N`, `3|N`, `N>=36`,
and the original `t=N/3`,

\[
G_+=-\partial_0^c c_2\ge\frac{W}{2c_2}>0.
\]

Its [physical strictness argument](reader_slope_20261202/spectral_reader_slope.md)
checks every mass-domain hypothesis of the original Wronskian supplier at
`kappa=1/7`. The complete polynomial witness has a nonzero pole at
`z=(1+sqrt(5))/2`; the original real gauge law is unchanged. The lower
bound uses only original-clock readers. The note also gives complete
thermal commutator-square formulas and the explicit stronger-slope bound

\[
G_+-|\partial_0^c c_1|
\ge-\frac6{N+6}
\left(\frac{N-6}{N+6}\right)^{(N-6)/12}
\sqrt{c_2^2-c_1^2}.
\]

The last right side may be negative. Thus scalar reader-slope strictness
is proved, while positivity of the full Ward spin weight remains open.
No numerical lower rate for the physical Wronskian is inferred from the
complex pole.

The [native-frame repair](reader_slope_20261202/native_reader_frame_correction.md)
corrects an incompatible Clifford/source frame in the earlier four-test
argument. Two complete tests, on the source and its coherent adjoint,
restore the original four-reader Gram constants. Both earlier live proof
files now carry correction notices; their historical text and immutable
source hashes remain available. Every original coherent density term,
contact and output row stays in the corrected calculation.

The [distinct internal AI review](reader_slope_20261202/reader_slope_independent_review.md),
independent complete native diagnostic, author receipts and root replays
are bound by the [integration record](reader_slope_20261202/integration_receipt.json).
These finite checks do not evaluate the unrestricted interacting gauge
integral or constitute Lean verification. The complete signed endpoint
criterion remains unproved, and the reviewed map `1.5.0` score remains
`1012/25=40.48`. No score or acceptance files are changed.


## Signed opposite-cut residual through the propagated current

The [signed-current packet](signed_propagated_current/README.md) continues
directly over `cd64048`, preserving its negative-endpoint reader-slope
theorem and native-frame correction. The original Ward pairing and weight
stay fixed.

- [Complete signed bound](signed_propagated_current/signed_propagated_current_bound.md):
  six-step padding moves the centered derivative onto the entire residual.
  The original propagated current, an exactly paid signed center, and
  a complete two-current Gram give an upper certificate without assuming
  the full Ward matrix positive. The differentiated physical remainder
  is still present.
- [Inward original-current lower bound](signed_propagated_current/inward_current_lower_bound.md):
  the scalar null coefficient dominates the inward Wronskian plus
  `c_2(N/2)G_+(N/2-(s-t))>0`, retaining the original weight at `t`.
  This proves the inward scalar refit is well defined even for an
  indefinite Ward matrix. A full coherent finite diagnostic keeps the
  derivative reading negative despite a strictly positive Wronskian.
- [Complete signed electric–magnetic form](signed_propagated_current/signed_electric_magnetic_current_cut.md):
  the full identity-readout first-order terms cancel, leaving the exact
  current-normalized outer-cut bound `2^32 N^3/beta`. The gamma-zero
  first-order term and intervening-transfer commutators remain. This
  added even form is not the original odd Ward residual.
- [Complete compact tests](signed_propagated_current/compact_signed_current_test.md):
  both periods36 and96 satisfy the signed sufficient comparison. At96
  the normalized signed upper certificate is below `293/1000`, while
  the earlier upper certificate is above `309/1000`, giving strict
  improvement greater than `2/125`. At36 the new certificate is valid
  but weaker. These reference calculations retain every mode and
  thermal orientation; they are not interacting sign claims.

The three primary algebraic programs pass `11700+6005+4788=22493`
exact assertions, with `15360` inherited coherent-source checks reported
separately. All four primary receipts have byte-identical separate
replays. Independently written review programs pass `130+215+134=479`
additional exact assertions. The [scope audit](signed_propagated_current/signed_current_scope_audit.md)
retains the full B08.3.3 acceptance: **the actual negative numerator
at every prescribed cutoff is still unproved; score stays1012/25=40.48.**


## Folded spin polarization in the original Ward weight (2 December 2026)

The [folded-polarization continuation](folded_polarization_20261202/README.md)
proves an actual bound relative to the original current, with
`G_+=-partial_0^c c_2>0` and the inherited positive Wronskian `W`:

\[
\frac{W^2}{c_2}
\le\|\text{complete folded Ward reader}\|_t^2
\le\frac{W[W+(N/6)(\partial_0^cc_1)^2]}{c_2}.
\]

The bounded full reader multiplies each ordered current matrix element by
`G_+ I-(partial_0^c c_1)(lambda_r^(N/3)-lambda_s^(N/3))/(lambda_r^(N/3)+lambda_s^(N/3)) gamma_0`.
Complete Majorana adjunction preserves the original real signed Ward
pairing and gives its exact complex derivative-null pairing. The proof
retains every physical state, source output, contact and independent
history. It uses no positive Ward-matrix premise or exponential
normalization conversion. A second complete midpoint fold has an exact
norm in three original source readings.

The packet also proves a strict folded-polarization interval and an
actual midpoint magnetic derivative bound. Its original-link calculation
separates two flat modes of the one-slice Gaussian from their actual
magnetic color contraction and the nonzero differentiated-density
coupling. These are not claims about a gap of the integrated transfer.

Three separately reviewed primary implementations pass
`1424+2988+157=4569` exact assertions; their final receipts have
byte-identical separate replays. The twenty manifest entries bind
fourteen distinct immutable source addresses and Git blobs. The full
residual Gram determinant is retained, including its complex mixed term.
Its required strict current-relative comparison remains unproved, so
B08.3.3 and the reviewed score `40.48` are unchanged. No interacting
Wilson gauge integral or Lean verification is claimed.

This append preserves the concurrent signed propagated-current results
at `a71504f1fa804ea6d253277eee4e7a2974a13168`; the two signed approaches
have distinct residuals and no unproved transfer between them is used.

## Reviewed analytic continuation, 5 December 2026

The [new bounded continuation](analytic_continuation_20261205/README.md)
adds a full-connection negative-mass inverse with every boundary cofactor,
complete four-output density-derivative bounds, full-spectrum Haar
translation, an actual thermal magnetic-contact lower bound
`3/(53248 beta^2)` per spatial volume, and a complete canonical Majorana
lattice-energy bound `log148`. The contact holds for beta >= 128; the
energy bound becomes `N log148` in the stated physical units. Complete
fundamental-channel contraction also gives the original kinetic insertion
defect at most `2/beta` per link and `8/beta` per plaquette; its generic
upper-bound-only transfer through a noncommuting density is disproved by
an exact full-channel counterexample.
The actual separated-current Ward sign and its required finite prefix
remain open. Six exact replays and their distinct reviews are frozen in
the linked receipt. The canonical Wilson--Majorana score stays
`1012/25 = 40.48`.


## Complete-clover uncertainty and improved fractional smoothing

The [reviewed continuation](analytic_continuation_20261205/README.md#reviewed-complete-clover-and-fractional-convolution-continuation)
adds an unconditional kinetic-cut clover floor, complete-spectrum
one-link smoothing, a volume-independent domain bound for the entire
inverse-square-root mass frame, and a stronger fractional-convolution
lower bound. Every clover leaf, original coordinate and representation
remains. Four separate internal AI reviews and 2197 distinct exact
assertions accompany the proofs. The physical current contraction,
polar placement and complete two-arc Ward comparison are not replaced
by a coefficient-leg inequality. No scoring gate closes.


The [subsequent full-product/current extension](analytic_continuation_20261205/README.md#reviewed-full-product-and-actual-current-continuation)
now proves exact positivity of every fractional Wilson gauge convolution,
a full-product bound for the actual contracted magnetic row, and an
arbitrary-current polar comparison with an explicit volume-independent
magnetic contact floor at fixed beta. The two new independently reviewed
proofs have 280 exact assertions; the whole new continuation has 2477.
The separated two-arc Ward comparison remains unproved.
