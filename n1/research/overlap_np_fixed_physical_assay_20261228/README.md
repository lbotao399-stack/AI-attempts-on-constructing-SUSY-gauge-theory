# Fixed physical neutral finite-part assays (research-only packet)

OpenAI Codex · 28 December 2026 UTC. This packet is an audit of two exact one-point reductions in the existing massless adjoint-overlap Common hierarchy. It does not change the original field, scalar/contact prescription, physical fit, normalization, or measure. It establishes no numerical condensate, unconditional gap, nonperturbative flat correction, or rubric completion.

## Contents and replay

1. `zero_mode_retained_assay.md`: exact finite-period conversion of a fixed compact partition-of-unity profile to a constant-profile singleton read; final translation scalar vanishes on this profile. Original retained-start error is fixed-period and uses the same selected history.
2. `terminal_pressure_and_gram.md`: exact homogeneous terminal one-label pressure derivative, conditional Cauchy pressure certificate, exact limitation of the existing local-kernel volume comparison, and conditional rank-one gapped reflected Gram certificate.
3. `check_pressure_and_gram.js`: deterministic exact rational algebra checks using JavaScript BigInt. It checks the finite-grid profile analogue, one-label disjoint packing differentiation, physical site-volume conversion, Cauchy central difference bound, guaranteed small Rouché radius, and positive spectral Gram inequality (including why a larger zero-energy space is not a chosen vacuum mean).

Run from this directory:

    node check_pressure_and_gram.js

Expected exact output:

    PASS 2942 exact rational checks; algebra only, no physical VEV or grade.

No external dependencies or numerical gauge integrations. The checker was executed successfully; its algebra fixtures cannot establish the additional dynamical hypotheses.

## Primary source pins

All paths below are under `n1/research/overlap_adjoint_20261205/` in the original SUSY repository; the hashes below are the immutable primary Git blobs read for this packet, not guessed filenames. The declared input main commit in the Common, Products, Columns, Limits and Translations packets is **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**. The Local packet declares input **9b06a37e3177aee93f73b9c17b3df7a0cebeacc8**.

| Primary source | Exact blob | Used statement |
|---|---|---|
| overlap_schedule_common_dec26.md | c07cdcd69795530093b3566ba10ce8640ca61923 | §1(1)–(3) common spacings, terminal lower; §2(5)–(7) lifted kernel side comparison |
| overlap_schedule_products_dec26.md | 6e9b4c707fe61b3e652d119cd70eb058fc749b41 | §1(1) original physical conversion; §2(3) one-label ordered inverse; §3(6) same-history comparison; §4 full singleton scalar removal; §5(11),(12) measured operator |
| overlap_schedule_columns_dec26.md | 0af3494e8e99bbc22130965f8848da43fbe0af50 | §1 shared numerical readings and profile derivatives; §2(2) raw linear map |
| overlap_schedule_limits_dec26.md | 6cb1cb6755310124994ad9b99596bf95b2c66336 | §1 fixed finite-list scope; §2(1) fixed-period complete source density and retained-start estimate; §§2,4 selected cutoff/period compactness |
| overlap_schedule_translations_dec26.md | 5f988c639db34254db83b538ce41e709b3d2a66e | §1(2)–(4) separate microscopic and terminal-grid covariance; §2(5) averaged logarithm and scalar; §3 fixed-period comparison |
| overlap_division_local_dec24.md | 4eaabd8fabdb19f3d377fe7701b94e11e091efe7 | §2(2) frozen unmarked trajectory and exact marked exponential/packing extraction; Extraction identity with literal indicator complement |

The underlying November manuscript is the primary repository `yang-mills-group/OpenAI-informal-20261115`, commit **6ca21d98b4022263fd7f2a3de5b5913b8495ee02**, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, with the hypotheses invoked by these original packets. These results inherit the original Common/Local/Products/Limits hypotheses and selected four-axis AP family. No unrelated trajectory or source is introduced.

## Independent review receipt

Independent reviewer (944scope), 28 December 2026 UTC, narrow ACCEPT of both notes:

- Exact grid partition-unity identity, separate original scalar/nonscalar covariance and zero final scalar; all external derivative-profile coordinates vanish under equivalent constant evaluation, not the genuine field derivatives/lower field coordinates. Use constant profile only as finite-period algebra, and the fixed compact profile norm for the original volume limit.
- Exact one-label terminal derivative of analytic exponential/packing, original physical site-volume factor; exact central finite-difference error and exponentially small *guaranteed* Rouché radius from volume-exponential bound. No assertion of actual nearby zeros, uniform zero-free disk, or pressure derivatives.
- The Common side comparison controls local RG kernels, not normalized Gibbs expectation across volumes. Fixed-degree bounds do not give homogeneous source-pressure analyticity.
- Positive spectral Gram inequality is conditional on the actual same-sector field, measured two-point entries and established rank-one gapped vacuum. In multiple-vacuum space it only bounds the P0 projection norm.

The independent acceptance is restricted to these algebraic reductions and inherited original fixed-period estimates. It does not evaluate any retained expectation and does not transfer a charged chiral atom to a neutral scalar.

## Exact staged byte hashes (SHA-256)

| File | Bytes | SHA-256 |
|---|---:|---|
| zero_mode_retained_assay.md | 12692 | b108ff1d90a9e9328bafc7b432a0cb020373b31625f19f2468226fe82bf7e8c0 |
| terminal_pressure_and_gram.md | 12701 | df6e410b1e9c2fcfcd36b99bee8a789d05634580f8e3fddfae8e96ac66584443 |
| check_pressure_and_gram.js | 4496 | d427e714400c5034d1cc8458aeffa911e342f3dbadda1629d8500417e081561f |

The three files were read back from staging and hashes verified. No score or gate is changed.
