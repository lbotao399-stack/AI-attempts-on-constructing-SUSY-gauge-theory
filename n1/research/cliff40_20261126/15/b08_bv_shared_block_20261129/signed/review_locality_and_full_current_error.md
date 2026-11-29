# Independent internal review of locality and the full-current error bridge

Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent `/root/bv_match_36`.
Authors reviewed: `/root/bv_block_36` and `/root`.
Date: 29 November 2026. This is an internal AI analytic review and
independent read-only replay, not external human review or formal proof
verification.

## Reviewed immutable bytes

| File in this packet | SHA-256 |
|---|---|
| `blocking/separated_support_and_fine_locality.md` | `c3738e6575f5d55627517333f7b6c58ce936b75b5799d2ff98599e214821d722` |
| `blocking/verify_separated_block_locality.py` | `43fef742471871526244af4b3547906be71de907152efffbac836f841544ff36` |
| `blocking/separated_block_locality_certificate.json` | `d370d58ebaec68ccbd8af6c373e0002f1ab6417b69d9db715cc13af28b82e4a4` |
| `source_error/full_berezin_current_normalized_error.md` | `d6e8397fe753b99b107b96d5801380956854975edf5d4459b84dac4cf2cde0d5` |
| `source_error/verify_full_berezin_current_error.py` | `58485c6f8348d5c2cc072f0c1f4c2fddb22fdd0461dd2d438cdad20fa696d8a0` |
| `source_error/full_berezin_current_error_certificate.json` | `22565683d8364b250dc46db3f8dac47aeefc17b7d93ec73450955766084fe984` |

## Locality, source support and contacts

The original probe has its Majorana field at zero; the three remote
source families use their fields at \(t,t-1,t+1\). None is on the
fine slice one. Therefore \(F_{sf}=0\), the conditional contraction
vanishes, and the retained source row is its original row. This does
not eliminate the probe's fine-gauge dependence. The displayed common
odd probe retains its entire clover, fine Pfaffian and boundary Schur
polynomial.

The local ghost on \(t\ge12\) acts on no fine or interface field.
The fine Pfaffian, Schur term and common probe are therefore invariant
for that selected variation. The exact first-ghost source equation is
the same complete original Ward identity. This support argument is not
used to discard contacts for another gauge variation or mass derivative.

I checked the sign of the fine mass insertion independently. The
ordered Gaussian contraction contributes
\(-\tfrac12\operatorname{Tr}D_{ff}^{-1}\). The squared conditional
mean contributes
\(\tfrac12\lambda_r^TC_rD_{rf}D_{ff}^{-2}D_{fr}\lambda_r\),
using \(D_{fr}^TC_f=C_rD_{rf}\). These are exactly the two terms in
equation (9). They agree with the full fine-Pfaffian and Schur mass
derivatives, and with the original normalized partition contact.

Each directional hopping term is unitary on the complete spin/color/
spatial space. The cross-block norm is one because its two original
temporal spin factors have orthogonal output ranges and their squared
norms sum to the full input norm. The geometric tail and its mass and
ordered gauge derivatives follow with the stated constants. A single
fine spatial-link derivative has operator norm one and trace norm
eight, with both link orientations retained.

The logarithmic Pfaffian branch is fixed by a nonvanishing matrix path
from \((4+m)I\). Gamma-five conjugation makes its complete traces
real. Its normalized value starts positive and remains on that branch;
this does not establish a sign for the retained physical Pfaffian.
The length-one and length-three traces vanish by path support, and
all closed length-two paths have a zero spin product. The complete
length-four plaquette spin trace is \(-1/2\). Eight rooted/oriented
circuits per positive plaquette consequently give

\[
\operatorname{Tr}H^4=-4\sum_p\operatorname{tr}_{\rm adj}U_p,
\qquad
[\text{first gauge term}]\log
\frac{\operatorname{Pf}(C_fD_{ff})}
     {(4+m)^{6N^3}\operatorname{Pf}C_f}
=\frac1{2(4+m)^4}\sum_p\operatorname{tr}_{\rm adj}U_p.
\]

The common scalar factor cancels from both original current-normalized
quadratic ratios. The field-dependent term and its entire tail remain.
No probability interpretation of a signed retained source is used.

## Full retained Berezin estimate and actual current denominator

The complementary Pfaffian bound retains every original variable.
For two full source rows, the exterior row product has norm at most
their two norms. The remaining skew submatrix has no larger operator
norm. The first derivative bound follows from the full unitary
skew-congruence form and remains polynomial at every kernel stratum.
I checked the factor equal to its Pfaffian degree and the power ten
in the Lipschitz estimate.

The clover norm bound gives the full color coefficient norm two.
Six complete Clifford planes cost twelve for \(\chi,S_0\), and
three planes cost six for \(T_0\). The spatial row norm has the
factor \(N^{3/2}\); the original four-spinor readout costs four.
The resulting raw bound \(576N^2 10^{6N^4}\) is conservative and
valid after the complete Haar/Berezin integral.

The error coefficient arithmetic is

\[
75N^3+\frac{18}{5}N^4<6N^4\qquad(N\ge36).
\]

I checked the inherited current-normalization input directly:
`inputs/complete_current_absolute_normalization.md`, blob
`ee87acb2932d1e72a5e80942dcbd982323f8d115`, equation (3), bounds
\(N^3Z_Nc_2\), and therefore yields exactly the raw lower bound
used in the reviewed proof. Its weaker displayed form at
\(\beta_N=4\log N>1\) has the correct inequality directions.
This input theorem is reused, not claimed as a new proof in this review.

The quotient calculation retains both product errors and the error in
the same current square. Its conservative factor
\(128(M/h)^3(e/M)\) follows from the displayed denominator margin.
At the proposed explicit depth, the exponential coefficients and
powers of \(N\) give the stated \(N^{-p}\) bound, and the tail and
denominator assumptions follow from the same final inequality. There
is no circular denominator bootstrap.

The finite mass score is correctly identified as the complete
derivative of the finite weight. In particular the derivative of the
truncated inverse is not replaced by minus its square. The original
\(\Sigma\) formula is explicitly restricted to the exact law.
Likewise the all-depth local Ward equation is stated for hatted
amplitudes; it does not assume that an approximate vacuum partition
is nonzero. No normalization by that vacuum is used in the common
current-square theorem.

## Independent replay and verdict

I ran both default verifiers read-only. Their complete stdout receipts
are stored as `signed/locality_independent_replay.json` and
`signed/source_error_independent_replay.json`. Each is byte-identical
to its corresponding frozen certificate listed above. Each verifier
passed five scientific method groups. The locality verifier additionally
records one separate provenance group; the root source-error verifier
does not label a separate provenance group in its receipt.

Both reviewed theorems pass this analytic review. They give actual
finite-block and fully integrated approximation-error bounds at the
prescribed coupling, including the negative mass cap and retained
kernel strata. They do not evaluate a signed physical center, exclude
the original determinant from zero at a candidate mass, or construct
the required asymptotic tuned family. No acceptance increment follows
from the reviewed error theorems alone.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_match_36`.
