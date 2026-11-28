# Distinct whole-proof review of the constructive Haar and Ward corrections

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_454`. Author reviewed: `/root/current_sign_454`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3, PR 166.
Immutable input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`, tree
`6da8e88c63de96d5ff8edd83dca3d97cabe8bf13`.

**Decision: accept the complete polynomial corrections and their exact
signed remainder. No actual integrated sign, admissible tuned mass, or
new milestone credit follows.**

This is a separately tasked internal AI whole-proof review, not external
human refereeing or formal verification. The manuscript, verifier,
author output, independent replay and four input source documents are
bound in `constructive_haar_ward_review_receipt.json`. The coordinating
agent proposed the plaquette correction; the reviewed author derived
its full drift and the complete original-source vector correction. The
full original Ward theorem is inherited input and earns no new credit.

## 1. Complete plaquette correction

I checked the original generators `T_a=-i sigma_a/2`, the full action
`A=S_W/4`, the four distinct links of each original plaquette, and the
definition of the weighted Haar generator. On one plaquette the summed
first-derivative square and second derivative are respectively

\[
\sum_{e,a}\left(X_{e,a}\frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right)^2
=1-\left(\frac{\operatorname{tr}_{\mathbf2}U_p}{2}\right)^2,
\qquad
\sum_{e,a}X_{e,a}^2\frac{\operatorname{tr}_{\mathbf2}U_p}{2}
=-3\frac{\operatorname{tr}_{\mathbf2}U_p}{2}.
\]

The complete product rule therefore gives the exact Laplacian
`8(tr U_p/2)^2-2` for the proposed correction `1-(tr U_p/2)^2`.
The action gradient and correction gradient have the same minus sign.
The weighted drift consequently has the minus sign and coefficient
`-2 beta` in equation (5) of the manuscript. The ordered pair of
plaquettes in that equation includes all cross terms sharing a link;
disjoint supports give literal zero derivatives. The diagonal part in
equation (6) does not replace the full drift.

At central plaquettes every first trace derivative vanishes, while
every plaquette contributes exactly six to the Laplacian. With all
`6N^4` original plaquettes and all independent histories this is

\[
\mathcal L_{\beta,r}H=36rN^4.
\]

At N=36 the complete two- and four-history values are respectively
`120932352` and `241864704`. Thus this correction really escapes the
previous total-action/direct-source obstruction. It does not establish
a positive integral: its complete weighted Haar integral is zero.

## 2. Raw Ward identity: independent sign and factor check

I read the original odd variation, its Haar/Berezin divergence, its
full action variation, the complete cubic defect, the original two
trace functionals, and the exact localization at `t=N/3`.

For the localized parameter, all varied links and fermions are
separated from the original probe. Hence its gauge and fermionic
source contacts both vanish by their actual supports. At fixed gauge
field, the fermionic shift is independent of the fermions, so its
Berezin derivative integrates to zero. It follows that the weighted
gauge divergence of the full link insertion equals the negative of
the full action variation contracted with the probe, exactly as in
equation (10). This step does not assert that the raw Ward residual
vanishes at a fixed gauge field.

The original matrix identity

\[
(C\gamma_\mu)^T=C\gamma_\mu
\]

and the commuting parameter put the original link velocity in the
order `(g/2) xi^T C` times the two-endpoint spinor row in equation (8).
The complete action variation has coefficient `xi^T C/g` times the
original Ward residual. Cancelling the invertible spinor factor thus
gives exactly

\[
\widehat s_i(U)+\widehat b_i(U)+m\widehat c_i(U)
=-\frac{g^2}{2}\sum_{e,a}
\left[X_{e,a}-\beta(X_{e,a}A)\right]
\ell_i\!\left(\text{complete link insertion in equation (8)}\right).
\]

This verifies both the minus sign and the factor one half independently
of the author's symbolic substitution check. All original link
orientations and both transported endpoints remain. Since the
localization lies away from the seam, no seam contact is discarded;
the underlying Dirac matrix still retains every thermal sign.

Differentiating the complete Berezin integrand produces the term
`-lambda^T C(X D_W)lambda/2` multiplied by both original source rows.
The bilinear is even, so moving it past a row has no Grassmann sign.
It is the four-Majorana coefficient required by the original point-split
cubic term. The sum of derivatives of the velocity's adjoint transport
has the original zero divergence; it does not cancel the derivative
of the fermionic density. Both density and row derivatives are present.

The complete polynomial formulation also covers Dirac-kernel strata.
No inverse of the physical Wilson matrix or division by a fieldwise
Pfaffian enters this derivation.

## 3. Two and four independent histories

I expanded the full numerator and determinant kernels from the input
Haar theorem against the vector correction in equation (12). After
moving the claimed right side of equation (13) to the left, the raw
remainder is precisely

\[
(\widehat s_2+\widehat b_2+m\widehat c_2)(U)\widehat\tau_1(V)
-(\widehat s_1+\widehat b_1+m\widehat c_1)(U)\widehat\tau_2(V).
\]

The weighted divergence of equation (12) is its negative, using the
raw sign just checked. Thus the corrected numerator is exactly

\[
mK_\delta(U,V)
 +\widehat b_1(U)\widehat\tau_2(V)
 -\widehat b_2(U)\widehat\tau_1(V).
\]

Zero vector components in the second history only choose the variables
in which integration by parts is performed. They do not remove its
independent full gauge or Majorana integral. All complete defect
coefficients, including the cubic term, remain in the signed remainder.

For the four-history residual, the first divergence is multiplied by
the negative uncorrected numerator in histories three and four. The
second is multiplied by the negative corrected numerator in histories
one and two. Those factors are independent of the variables being
differentiated. The two replacements give exactly equation (15), with
two independent defect factors. No pointwise square of a single history
is substituted for their product.

The identities are full complex polynomial identities in a complex
Clifford frame. Taking real parts for a real sign certificate is valid
with the input's original zero-imaginary-integral proof retained. It
does not amount to deleting a spinor component.

## 4. Complete responses and the remaining gap

The derivative of a normalized readout has both quotient terms in
equation (16). Every raw mass derivative has the complete even
`-Sigma` insertion; a differentiated cubic defect is retained. The
two-history mass derivative includes the derivative of the explicit
factor m and both factors of every source product.

The beta derivative of the weighted vector divergence contains both
the divergence of the derivative and the extra drift term displayed
in equation (17). The factor `g^2/2=2/beta` is differentiated. The
`g^2/4` coefficient in the original cubic defect and the full
Boltzmann weight are also differentiated. The common physical
partition remains; its exact cancellation in the final quotient is
not a replacement normalization.

The canonical kinetic gap and its displayed cap constants agree with
the input. The complete gauge derivative has the imported bound
`|D_i^a log v|<=4 beta`; its factor beta cancels the electric mark's
explicit inverse beta. The density bound `12/(1+m)` applies to the
canonical density itself. The manuscript explicitly distinguishes it
from a bound on an arbitrary marked density derivative. Neither bound
supplies an ordering of the actual electric and magnetic derivative
readouts, a sign of the retained cubic remainder, or a small relative
current estimate.

## 5. Verification actually performed

I read the entire proof and verifier and compared their imported
identities with the four immutable source documents. I replayed

```
python3 -I -B /workspace/scratch/b6160f8cb825/signal454-sign/verify_constructive_haar_ward_attempt.py --source-root /workspace/scratch/b6160f8cb825/susy-live --output /workspace/scratch/b6160f8cb825/signal454-scope/author_replay/constructive_haar_ward_replay.json
```

All four declared scientific groups passed. The first uses every link
and plaquette of four complete period-three quaternion configurations:
1296 links and 1944 plaquettes in total. Their off-diagonal drift
coefficients, in the order recorded by the replay, are exactly

\[
-\frac{27}{4},\qquad \frac{71}{8},\qquad
\frac{55}{4},\qquad \frac{47}{4}.
\]

These finite tests check local full-field algebra. They do not evaluate
the physical N=36 gauge/Majorana integral. The complete spinor group
checks all four gamma matrices and both original trace functionals.
The raw Ward sign additionally has the analytic derivation in section 2
of this review; the abstract algebraic substitutions in the verifier
alone would not have established that sign.

Reviewer replay and input provenance add no scientific groups or score.
The receipt verifies the four source blobs against the full immutable
input tree. The complete canonical coupling and physical target are
unchanged. Actual numerator signs, tau-pair nonvanishing on an intended
common search interval, and admissible masses with the required scaled
residual remain unproved. The canonical score remains **40.42**.
