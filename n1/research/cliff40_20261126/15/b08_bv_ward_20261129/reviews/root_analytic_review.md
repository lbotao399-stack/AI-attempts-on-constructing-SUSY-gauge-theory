# Coordinating analytic review of the finite BV–Ward pilot

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Authors reviewed: `/root/bv_match_36`, `/root/bv_block_36`, and
`/root/bv_cost_acceptance_36`. This is an internal AI analytic review,
not external human refereeing or formal proof-system verification.
The root-authored trajectory and legacy-scope notes receive a separate
review from `/root/bv_match_36`; they are not self-certified here.

## 1. BV convention and complete original Ward coefficient

I independently checked the left-derivative product rule and the
opposite antifield signs for even link and odd Majorana coordinates.
They give `(H_xi,F)=Q_xi F` and `Delta H_xi=div Q_xi=0` for the
original variation. The repository's left-multiplication derivatives
have the negative Lie bracket; the positive structure-constant term
in the odd-cotangent Laplacian is therefore required. The exact
quaternion test detects its omission by a nonzero square.

For an odd source on the left,
`Q_xi(eta chi)=-eta Q_xi chi`. Moving the odd action variation past
that source gives exactly

\[
[\eta]\Delta e^{-S_{\rm total}+\eta\chi+H_\xi}\big|_{*=0,
\ \text{linear in }\xi}
=e^{-S_{\rm total}}[(Q_\xi S_{\rm total})\chi-Q_\xi\chi].
\]

I also checked both source-contact signs when the sink source is
present. The complete action variation keeps the point-split cubic
term, and the local antiperiodic ghost gives the original central
difference with exact factor `1/g`. The actual clover support makes
the probe contact vanish only at the separated original cut. All
four spinor outputs survive before the two readouts. The original
ordered trace has its minus sign, factor `1/(N^3 Z_N)` and both arcs;
at period 36 they have lengths 22 and 10 with four marked steps.

The finite identity proves the ordered Ward equation, not a zero
unintegrated quantum master defect. The external-ghost qualifier is
essential to the statement about higher-degree terms: an enlarged
ghost phase space would require additional matched divergence data.

## 2. Compatible block

The two-link product map is a global Haar-preserving coordinate
change. Differentiating it gives the transported second-link term;
the displayed field-dependent cotangent lift reproduces that term.
The full fine Majorana slice has even dimension `12 N^3`, so its
reordering has no extra sign and its charge normalization factors
correctly. The seam and physical time labels remain unchanged.

I checked the skew Schur complement, conditional source mean and
positive sign between the ordered two-source contraction and the
mean product. Their full derivatives retain the fine Pfaffian,
source rows, inverse derivative, retained quadratic insertion and
normalization. Only the fine inverse is used in the general theorem.
Its Hermitian-part inequality gives exactly `2592/2591` on the
whole original cap. The remaining physical matrix and determinant
need not inherit that bound.

The BV pushforward argument is coefficientwise finite integration
by parts with the complete induced density. It does not assume an
effective quadratic Wilson action or discard higher antifield terms.

## 3. Actual Wilson cubic and gauge/source response

I checked the actual five-link support, adjoint derivative signs,
all clover derivative occurrences and the original gauge action
normalization `S_W=2 sum_p(2-tr U_p)`. The ordered four-field Wick
contraction has the negative trace term in equation (2) of the
response proof. Its subtraction gives the positive Pfaffian score
in the derivative of the unnormalized two-source coefficient.

The complete Majorana shift is independent of the integrated
Grassmann variables. Its contraction against the gluino at the
other slice vanishes by the full matrix identity and disjoint
fermionic support; the overlapping clover contact remains nonzero.
Combining the gauge force divided by `g`, the cubic term multiplied
by `g`, and that source contact gives precisely the negative
source-inclusive gauge divergence. The nonzero-entry enclosure
bounds the BV coefficient divided by `g`, as corrected before
freezing. It is a conditional finite fixture value, not an
integrated sign.

I verified the scope of every measured count: 132 derivative-pair
occurrences, 62 distinct pairs, 6,336 generated Wick summands before
zero simplification, fifteen full four-spinor comparisons, fifteen
vacuum and fifteen additional bordered Pfaffian derivative checks,
and 218 cached distinct minors. Rank 24 describes source rows with
their differentiated probe rows; all 36 physical fermion coordinates
are retained. One shared covariance and vacuum Pfaffian suffice for
the formulas. The reference run computes independent minors as a
check and does not demonstrate a measured factorization speedup.

## 4. Original pointwise Wilson witness

At identity links, the gauge force and the original Majorana shift
vanish. With fields supported on the stated two neighboring sites,
only their connecting Wilson hop contributes. I checked both hop
orientations and the graded sign in the complete cubic polynomial.
The displayed coefficient calculation is

\[
(-g/4)(-1)(-1)2=-g/2.
\]

The full forty-two-coefficient polynomial is retained. Its support
embeds in every original admissible period without a seam crossing.
The statement is valid for the whole mass cap and at
`g_N=1/sqrt(log N)`. The original clover probe and conditional
determinant vanish on that same flat field, so no physical sign or
tuning conclusion can be drawn from it.

## 5. Reuse, conditioning and acceptance

The eight-source fixture's 128 even-subset coefficients reuse one
vacuum Pfaffian and 28 covariance entries. Its 763 Wick monomials
are not independent quantities. The actual cubic data use further
rows, as the separate response calculation verifies. Both BV and
direct Ward can use the same full integration by parts; neither
receives an artificial workload advantage from using that identity
on only one side.

I checked the original twelve sink rows after combining differences,
four probe columns, all four output positions in both traces and
the complete mass/gauge normalization contacts. The product-error
bounds retain each bilinear error, and the quotient enclosures use
the same physical `c_2` and determinant. The exact fixed-field
dyadic test verifies those formulas on actual Wilson/clover data.
It is not a gauge-integrated center at an admissible original period.

The identity `P=m hat_delta+hat_b_1 hat_tau_2-hat_b_2 hat_tau_1`
is unchanged. No original signed integrated center, regular small
residual, or admissible tuned family was constructed. The separately
reviewed acceptance decision of zero new credit is consistent with
the unchanged rubric. No new mandatory slope, root, uniqueness or
finite quadrature condition is added.

## 6. Independent execution and frozen bytes

I independently executed all five declared method checkers, totalling
`11+1+3+1+5=21` scientific groups. The source-byte group is separate.
The actual response result was generated independently from the
frozen checker and compared exactly with the final author receipt.
The old block checker internally compares its full certificate and
prints a compact summary; the first root wrapper expected full JSON.
That output-interface comparison was corrected without changing a
mathematical assertion or the frozen checker. No result is assigned
to the unfrozen earlier response receipts.

The accompanying root replay receipt records the exact file bindings
and scopes. The final table below binds the scientific files reviewed
here. Subsequent GitHub validation and publication-integrity checks
are separate from this analytic review.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.

| Reviewed file within the packet | SHA-256 |
|---|---|
| `bv/matched_finite_bv_stokes.md` | `9df4793e750b8045220ea2134893f50a040ed3ab628f1fda5fd6a6cce09ccef0` |
| `bv/verify_matched_finite_bv_stokes.py` | `a61d26c093f8767c757b45c732bec9f2ebddf4f569ba31d9c5fd3d29b66fabcf` |
| `bv/matched_bv_verification.json` | `6a223c8e161938003dd3fc26eab51c0c0e3dbbe0892f572a1ab1426a9e1dfcc1` |
| `bv/pointwise_wilson_defect_witness.md` | `b665f649bc538445c488b70fe05e51f9fa11ed277185f8754de9684854a45733` |
| `bv/verify_pointwise_wilson_defect.py` | `356993520703aa486b72ae8164cbbde485235d4de48251f73b6900012f687d9a` |
| `bv/pointwise_wilson_defect_certificate.json` | `521e5303461488aac5fcbac24cb422a21e3d26986b35503bd7d675a8a5944b8d` |
| `blocking/compatible_temporal_bv_block.md` | `cd174f669d917ee552b8969c2ee5d99764ade9dd454b8ba68138e87ca64d2a8c` |
| `blocking/verify_compatible_temporal_bv_block.py` | `2680799822a02478df4743722a485d3ed22c6923ae179145c216e6fb06f3dda9` |
| `blocking/compatible_temporal_bv_block_certificate.json` | `e27b19feb56276cb06f664b104c702ac453e7ae96874cb55a332ba5d5528561a` |
| `comparison/reused_pfaffian_cost_and_error.md` | `a6ffdd7ce341dce460f91ad97cfe95dcb50598915df4d1c91abc55465ad76bcf` |
| `comparison/verify_reused_pfaffian_families.py` | `4652b4230c494fba70bca7c92178bf3a911772cf0ff0d455bc908759f783f545` |
| `comparison/reused_pfaffian_verification.json` | `5b42ab255c9bcefd1d149074ae8a33f3197acedd5115fda93fd9031040507384` |
| `comparison/wilson_fixture.py` | `743a153a0559e234084e5a7b724693b41130d840815d6579efd7b0bfbe678fd3` |
| `blocking/actual_wilson_cubic_response.md` | `7acddc9ff5a95d4ff280fcb0ea941f81127a3293e557af79759e79a317f85baf` |
| `blocking/verify_actual_wilson_cubic_response.py` | `1c6c9535c4f2b48de55d7a6685da0b51198579891d7b0fd4ba3c04eae3cb9c6e` |
| `blocking/actual_wilson_cubic_response_certificate.json` | `95745c76ab5d944aa070fe8b703a7ca187114001cd01d343e2a24c708d91287f` |
