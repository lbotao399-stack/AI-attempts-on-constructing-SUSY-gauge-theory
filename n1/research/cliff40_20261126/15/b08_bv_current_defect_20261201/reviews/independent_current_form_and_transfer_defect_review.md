# Independent review of the complete current forms and transfer defects

1 December 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_new`, distinct from `/root`,
`/root/signed_estimate`, and `/root/endpoint_structure`.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3, PR239.
Scientific input: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

**Decision:** the three reviewed notes prove their displayed bounded
mathematical statements. Their exact verifiers independently replayed
successfully, and each replay's entire standard output agrees byte for
byte with its saved receipt. These results alone complete neither
physical endpoint atom. This is a separately attributed internal AI
review, not human refereeing or formal verification.

## 1. Exact reviewed bytes

Paths are relative to the present packet.

| File | Bytes | SHA-256 |
|---|---:|---|
| `transport/complete_current_first_order_forms.md` | 9884 | `27c4750d9b237fff7682c56ba21136ba5322aa6d041123044bb619b633be93c0` |
| `transport/verify_complete_current_first_order_forms.py` | 10843 | `8ecdf5364d171ef728e6e96d5ce7f04180aba59112e0e1bdd231e5ab8eb5b0e2` |
| `transport/complete_current_first_order_forms_receipt.json` | 1012 | `2991c9df301cf695efd8351a45a37ff63a13887decea695e43f5e176afe1dc6b` |
| `signed/complete_wilson_derivative_form.md` | 13283 | `5735fae887be838cb20c57a90d86487a9fe004cd8448d3896d57ff8d4a358f57` |
| `signed/verify_wilson_derivative_form.py` | 8869 | `0e9fd19aef0325a80bcda16951c5ff876d66bf92e3bbe780af72e0f077340233` |
| `signed/verification_receipt.json` | 923 | `4b89456e642d282f926ee2e391cb0209c73bac8ceeb6c523c0337631b61b68b1` |
| `endpoint/complete_source_plane_transfer_defect.md` | 19083 | `28e163b48f6be06b9e589d947b76bf062d0318843dcf7717b8539dee7fff7f2c` |
| `endpoint/verify_complete_source_plane_transfer_defect.py` | 12999 | `56f30fe155b4551a5499fe04e0a461f9fa70a83412410b84b1afcf1af2606527` |
| `endpoint/complete_source_plane_transfer_defect_receipt.json` | 3845 | `ef526f175f36ceab6483f3258fa02add2c7d5b69e92fc1a827a37a6a2fd5789c` |

The inherited current-energy input is
`b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md`,
Git blob `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`.
The independent frequency input is PR207 commit
`375d6163f41b28920b69e719b300b5aaa38eb3a5`,
`n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md`.
It is an explicitly identified external input, not silently described as
merged PR239 evidence. The review uses its whole-source ratio conclusion;
it adds no restriction of the physical field or spinor outputs.

## 2. Gauge-dependent first-order forms

The exact imported logarithmic moment in the original complete current
is

\[
2414+\frac{2093}{30}\log\beta.
\]

The scalar tail inequality in equation (2) of the reviewed transport
note implies its equation (4) by completing the square. The second
derivative of the square-root term is precisely

\[
-\frac{\beta(\beta-1)}
 {[h^2+(2\beta-1)h+1/4]^{3/2}}.
\]

It is nonpositive for the admitted beta range. The right side is also
increasing in the nonnegative logarithmic energy. Jensen therefore
applies to the complete positive Hilbert–Schmidt spectral measure,
including the sum of all four original output columns, and gives the
displayed equation (6). In particular the proof obtains the form domain
of the positive square root of the complete Casimir. It does not obtain,
or require, the stronger square-integrable first derivative of the
physical column.

The multiplier estimate follows from the product rule in the direct
sum of the function and its three Haar derivatives. The two boundary
norms for interpolation are the multiplier's ordinary norm and that
norm plus twice its derivative budget. Interpolating at one half and
squaring gives exactly equation (8), with the product of those two
boundary bounds. Applying this to the adjoint multiplier is justified:
the real Haar derivations commute with adjunction, so their derivative
budgets agree. No commutation of a link-dependent multiplier with the
Casimir is asserted.

Equation (9) follows because each Haar derivative commutes with the
complete Casimir. On degree n its factor is

\[
\frac14\left[(n+1)-\frac1{n+1}\right]
=\frac{n(n+2)}{4(n+1)}.
\]

Cauchy–Schwarz over the three derivatives, followed by equation (8)
for the adjoints, yields the exact factor one half in equation (11).
The left side is the continuous quadratic-form extension specified
by equation (10). This resolves the domain issue that would arise if
the same display were treated as an ordinary operator trace on an
unproved derivative domain. The form bound extends to arbitrary
coefficient Hilbert spaces and the direct sum of the four physical
current columns.

The reviewer checked the polynomial energy and inverse-energy formulas,
their complete degree-two domain and degree-three multiplication target,
the exact Haar moments, and the Hermitian elimination used by the
checker. Its 56 positive pivots certify the finite fixture actually
tested. They are not the reason the all-degree analytic theorem holds.
The entire constant-output countercheck, with traces four and eight,
correctly shows why the derivative cost cannot be discarded.

The resulting normalized bound tends to zero on beta equal to four
times log N when the stated coefficient and derivative budgets are
uniform. All scalar transfer and marked-source factors remain in the
original current divisor. The paper correctly leaves the identification
of the polar-transformed physical insertion with this ordered form open.

## 3. Complete Wilson derivative forms

Direct differentiation of the full convolution kernel gives the two
orientations in equations (3)–(4) of the signed note. The right derivative
has the positive Pauli trace of the product containing U-adjoint, K, U;
the left derivative has the negative Pauli trace of the inverse ordered
product. The auxiliary fundamental trace is unnormalized and contributes
the factor two in the physical current norm.

The homogeneous harmonic decomposition retains both terms. After the
full fundamental trace their exact weights are

\[
\frac{n+2}{n+1},\qquad\frac n{n+1}.
\]

The second weight is absent at n equal to zero. The positive Turán
identity orders the two consecutive square-root ratios. The derivative
of the comparison function in equation (12) is negative on the entire
required interval. This proves the stated comparison of the two full
transport orders, including their closed nonnegative forms and arbitrary
coefficient spaces. All complete representation degrees remain in the
analytic argument.

For a coefficient independent of the differentiated link, the square
expansion in equation (14), with the Pauli matrix on the lifted input
index, gives exactly the square-root term plus one quarter of the raw
transport energy. Inserting the physical denominator two yields the
right side of equation (16). The reviewer verified that the note uses
the actual inherited bound

\[
\frac4{\beta^2}
+\frac{12070+(2093/6)\log\beta}{\beta},
\]

not the unrelated smaller coefficient proposed and withdrawn before
the final text. The inherited note already controlled both transport
directions separately. The new claim here is their exact ordering and
the signed first-derivative consequence, not a second award for either
inherited moment estimate.

The coefficient independence assumption is substantive in this proof.
The separate transport note supplies a correctly stated extension for
link-dependent coefficients. Neither note identifies a general mixed
Ward insertion with its same-column form. Transforming between kinetic
and potential presentations requires conjugating the whole operator
and both source arcs, as the final note explicitly states.

## 4. Complete source-plane and independent-history defects

For arbitrary complex electric/magnetic coefficients, the two shifted
full amplitudes have cross inner product equal to the unshifted full
source Gram. Their scalar critical factors multiply to one. Expansion
proves the nonnegative square in equation (3) and the average identity
following it. The uniform fixed-step ratio conclusion of the pinned
frequency theorem therefore proves equation (5) uniformly on the
entire two-source coefficient space, including cutoff-dependent
combinations. No lower bound on its smallest Gram eigenvalue is used.

The tensor calculation applies the operator norms in that same Gram
space. The simultaneous difference is the sum of difference tensor
average and average tensor difference. The opposite-shift difference
has a minus sign between those terms. Both full norms are bounded by

\[
\left(2\sqrt\varepsilon\sqrt{1+\varepsilon/4}\right)^2
=\varepsilon(4+\varepsilon).
\]

This proves the statement for arbitrary nonfactorized coefficients in
the two independent histories. It does not replace the product of two
integrated physical amplitudes by a single history. The scalar examples
establish sharpness only of the abstract comparison constant and make
no assertion about a physical eigenvalue.

The centered-response calculation retains the full spinor matrix. Its
error coefficient is exactly

\[
\frac{13442113}{13442112}\sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon.
\]

The same bound permits insertion of the complete gamma-zero matrix,
whose operator norm is one. Expanding both products of centered
responses gives equation (16); expanding the two linear responses
gives equation (17). Their factors of two and their actual complete
current/electric norms agree with Cauchy–Schwarz. These are absolute
error bounds, not signs of the two undifferentiated mixed expressions.

The final orientation is essential. With the displayed transfer powers,
c1 is the **positive** gamma-zero trace in equation (14). Exchanging the
two ordered states gives the inherited negative folded coefficient.
Equation (14a) correctly contains N/2 minus t before taking a centered
difference at fixed N; substituting t/2 before that difference would be
incorrect. The original tau2 has the positive centered derivative of
the gamma-zero mixed trace. The final equations (16)–(17) and checker
use those consistent conventions. The present review binds the
corrected bytes listed above, not the earlier draft orientation.

## 5. Commands actually replayed and their limits

From the packet directory the reviewer ran, without receipt-writing
options:

```sh
python -I -B transport/verify_complete_current_first_order_forms.py
python -I -B signed/verify_wilson_derivative_form.py
python -I -B endpoint/verify_complete_source_plane_transfer_defect.py
```

All three exited zero. Each full standard output was compared with its
corresponding saved receipt and matched byte for byte.

| Verifier | Independently reproduced finite result |
|---|---|
| Gauge-dependent forms | Both primary groups; 35 coordinate monomials, three Haar generators, all four outputs, full 56 by 56 matrix, 56 positive exact pivots with minimum 3775/5419 |
| Wilson derivative forms | Both primary groups; all 140 harmonic directions through degree six, 2099 cross-degree pairings, 81 positive Turán coefficients, every Pauli direction and all four output positions |
| Source-plane defects | Both primary groups; periods 36, 39, 42, 45; all ten ordered rows, four momenta, equal-gap entries, both arcs, complete 1600 by 4 tensor amplitudes, simultaneous and opposite shifts, both mixed-response bounds |

The programs evaluate exact auxiliary algebra. They do not integrate
the physical interacting measure or prove its uniform limit by finite
sampling. The analytic statements use their declared inherited physical
inputs and retain the complete original domains. The unresolved physical
insertion identification, endpoint signs, admissible critical masses
and original scaled residual are not inferred from these three notes.
Their separate completion increment is zero. A distinct large-mass
endpoint construction, if proposed, requires its own acceptance review.
