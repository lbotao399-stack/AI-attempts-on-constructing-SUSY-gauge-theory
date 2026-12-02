# Native reader slope at the original negative endpoint

Task `cliff40-16`, [Issue 150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150),
existing [PR292](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/292),
original Wilson–Majorana B08.3.3. Human operator: 李博滔 / Li Botao.
OpenAI ChatGPT, GPT-6 Astra Pro authors and the distinct internal AI
reviewer are attributed in the individual files. Scientific input:
`36a8350b928c93aa84a1be1c319dff7405d2d341`; live instructions and reviewed
assessment: main `496b64b7c802cf87e13431a8b22630ea45a352a2`.

## Actual complete-current lower bound

For the prescribed family

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3,
\]

[The native slope theorem](spectral_reader_slope.md) proves

\[
\boxed{
G_+=-\partial_0^c c_2
\ge\frac{W}{2c_2}>0,
\qquad W=c_1\partial_0^c c_1-c_2\partial_0^c c_2.}
\]

All readers on this right side use the original separation and physical
partition. The proof checks the mass-domain assumptions of the original
physical Wronskian strictness argument at `kappa=1/7`, then uses the
complete folded spectral inequality
`|c_1 partial_0^c c_1| <= c_2 G_+`. It does not depend on a quantitative
four-reader Gram estimate. The physical polynomial witness has the exact
nonzero pole coefficient

\[
\frac{\sqrt5}{7N^3\log N}
\left[
\left(\frac{1+\sqrt5}{2}\right)^{2N}
-\left(\frac{\sqrt5-1}{2}\right)^{2N}
\right](\gamma_0\gamma_2)_{ab}.
\]

The same theorem supplies a finite sum of complete commutator squares
for `G_+` and the additional lower bound

\[
G_+(N/3)\ge\frac N6\|\partial_0^c\chi\|_{N/2}^2>0.
\]

For odd periods the midpoint denotes an auxiliary positive-transfer
quadratic form, not a different lattice Ward clock. The complex pole
proves strictness; it does not supply a cutoff-uniform numerical norm
rate. The main lower bound is expressed in the original measured readers.

The stronger signed slope has the explicit original-reader estimate

\[
\boxed{
G_+-|\partial_0^c c_1|
\ge-\frac6{N+6}
\left(\frac{N-6}{N+6}\right)^{(N-6)/12}
\sqrt{c_2^2-c_1^2}.}
\]

Its right side can be negative. The scalar strictness theorem therefore
does not certify positivity of the original Ward spin weight.

## Corrected native spin-frame argument

[The source-frame correction](native_reader_frame_correction.md)
identifies an incompatible Clifford/source frame in the older four-test
argument. In the consistent native frame the entire adjoint electric
filled-state vector and the entire magnetic vector have disjoint output
supports. The first complete test controls
`|v_1-v_3|^2+|v_2+v_4|^2`; the same test on the complete coherent adjoint
controls `|v_1+v_3|^2+|v_2-v_4|^2`. Averaging their two valid bounds proves

\[
\begin{aligned}
\sum_a\|T_{\Phi_a}\|_2^2
&\ge2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
       \sum_{j=1}^4|v_j|^2,\\
\langle\Phi,\Phi\rangle_t
&\ge e^{-2640N^4}\beta^{-80N^4}\sum_{j=1}^4|v_j|^2.
\end{aligned}
\]

Thus the original constants survive. The proof retains the full
differentiated Gaussian density, higher-hole terms, both coherent orders,
outer density factors, smoothing factors and original partition.
Explicit notices now identify the superseded arguments in the live
[four-reader proof](../gram_changed_source_20261202/reader_closed_current_gram.md)
and [source-plane proof](../negative_mass_source_plane_coercivity.md).
Their historical text and immutable evidence are retained.

## Verification and provenance

The two author verifiers and the independently written native diagnostic
have separate receipts and root replays. Their exact scope, source hashes,
final assertion totals and publication checks are in the
[integration receipt](integration_receipt.json) and the
[distinct internal AI review](reader_slope_independent_review.md).

[The independent diagnostic](native_reader_independent_diagnostic.md)
keeps all sixty-four states, four output rows, both thermal orientations,
and the original two independent reader products. In twelve complete
finite fixtures, a strict scalar slope, strict Wronskian and positive
four-reader Gram coexist with either sign of the smallest Ward-weight
eigenvalue. These are algebraic scope tests, not Wilson gauge-field
counterexamples. A separate author fixture retains three noncommuting
full Gaussian densities and the entire electric anticommutator.

From this directory, with the immutable cache specified by the manifests:

```sh
python3 -I -B verify_spectral_reader_slope.py --source-cache SOURCE_CACHE --output root_spectral_reader_slope_replay.json
python3 -I -B verify_native_reader_frame.py --source-cache SOURCE_CACHE --output root_native_reader_frame_replay.json
python3 -I -B verify_native_reader_independently.py --source-cache SOURCE_CACHE --output root_native_reader_independent_replay.json
```

The source-first normalization discipline is the actual same-run marked
and unmarked density in the November `Calibration.lean` input, pinned in
the slope manifest. No QCD critical-mass theorem is transferred. No
unrestricted interacting gauge integral, Lean certification or hosted
continuous-integration pass is claimed.

## Unchanged acceptance

The positive-weight residual route still needs a sufficient estimate for
`G_+ - |partial_0^c c_1|` and a sufficiently small complete signed residual.
An equivalent direct signed estimate could also settle the target. The
complete original criterion remains

\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36).
\]

This packet does not prove that criterion. The reviewed Wilson score is
unchanged at `1012/25=40.48`; B08.3.3 carries the still-unpaid
`1/25=0.04`. No score, criterion or already-paid supplier is modified.
