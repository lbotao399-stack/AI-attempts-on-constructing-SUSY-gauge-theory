# Distinct review of the full square-root and retained-transfer moments

29 November 2026 UTC. Human owner: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
Original Wilson--Majorana B08.3; task `cliff40-15`, Issue 149,
PR 166. Immutable scientific input
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

The following frozen new files were reviewed in full:

| File | Author | SHA-256 | Bytes |
|---|---|---|---:|
| `../kinetic_square_root_rate.md` | `/root` | `61d43ba9511166bce18decd95f274a969159d4b973f26d287f12ad69ddb9aeec` | 12237 |
| `../moments/weighted_score_and_haar_forms.md` | `/root/moment_control` | `cdf58f968065b2cdff847de8e8101805e5124d824410fdc1d0c8e9ed8c3c7eff` | 7289 |
| `../ward/mixed_score_haar_control.md` | `/root/ward_cancellation` | `0fab316f40a3d5dc1eef26338a1fb7257dd7baba6203192cbf71fe05942e313d` | 10252 |

**Decision:** the complete all-mode estimates and their declared
actual-current applications pass independent analytic review.
The extra transfer half-power and kinematic operator norm remain
essential in each application. No physical numerator sign,
admissibility result or new acceptance leaf is certified.

The imported sharper score theorem is authored by this reviewer
and has its own distinct review by `/root/moment_control`. This
review does not serve as independent certification of that imported
authored result; it checks the new assemblies and calculations above.

## 1. Full spin coupling and the square-root rate

The conjugated Casimir in equation (2) is exact in the original
right-generator normalization. The original Casimir commutes with
the total Casimir because it commutes with each right generator
and with the auxiliary fundamental generators. The complete
tensor product of original spin `n/2` with `1/2` contains both
`(n+1)/2` and `(n-1)/2`, with only the zero-dimensional inward
case absent at `n=0`. Including the unchanged left multiplicity
gives precisely `2(n+1)^2`. Thus the joint functional calculus
gives the norm identity (4) on the entire gauge-function and
auxiliary space; no coupled channel or representation is missing.

The derivative bounds and exact Bessel ratio equation give both
quadratic roots in (7) with the displayed directions. Their
product telescopes to the full ratio `lambda_n/lambda_0`.
For `beta>=2`, `n<=beta`, the inverse-hyperbolic-sine derivative
is at least `1/2` on the complete required interval `[0,5/4]`.
This gives `n(n+2)/(4 beta)` exactly. The inequality

\[
(n+2)^2\le2n(n+2)+4
\]

and the maximum `4/e` then prove (10). For `n>=beta`, the
complete positive sum gives (11) and its `n/4` lower bound;
the same scalar maximum proves (12). For `beta<=2` the bound
by one covers the entire sequence. Therefore (13), including
the minimum with one, holds for all positive beta.

Before density weighting, each word term has exactly one local
commutator and one kinetic half-factor for each other distinct
bond. Its norm therefore has the factor `lambda_0^(q/2)`, where
`q` here is only the number of distinct bonds in that word. All
these powers cancel against the iterated local omission bound
after squaring. Repeated bonds contribute every occurrence in the
Leibniz sum but are omitted only once. This verifies the constants
`2`, `32` and `128` in (15).

The complete clover square has all 64 terms of coefficient modulus
`1/64`; its auxiliary trace costs two before squaring. The full
intensive spatial sum costs twelve before squaring. Consequently

\[
4\cdot128=512,
\qquad 12^2\cdot512=73728.
\]

These verify both bounds (17) and the exact current-normalized
constants in (19)--(20). The auxiliary factor two, both thermal
powers, every spinor output, and the extra `||T||_kin` are all
retained. Substitution `beta=4 log N` gives exactly (21).

## 2. Squared score and Haar forms

In the moment note, the split into `1<=n<=beta` and `n>=beta`
uses only the inherited positive Bessel lower bound. The complete
Casimir is bounded by `(3 beta/2)` times the logarithm in the
first range and by four times its square in the second range.
At `n=0` both angular and centered-score eigenvalues vanish.

The stated scalar maxima consequently give the full squared-score
constant `4/[e^2 beta^2 (log 2)^2]`, first-angular constant
`3 beta/(2e)`, and fourth-angular constant `256 beta^2/e^4`.
The simplifications use exactly `beta>=4`, `e>8/3`, and `e<3`.
All three color directions remain in the angular sum.

Congruence of the positive local density envelope is legitimate
on the common full smooth domain. Only its kinetic right side is
diagonalized; the proof does not commute T through a Haar
generator or a score. The bounded extensions and substitution
of the original complete Hilbert--Schmidt column therefore give
equations (10)--(15) at their stated orders and normalization.

## 3. Mixed score/Haar control and radial verification

In the mixed note, the low-label product is bounded by
`(3 beta/2)` times the cube of the logarithm; the high-label
product is bounded by four times its fourth power. Together with
the squared-score denominator this gives exactly

\[
\frac1{\beta^2(\log2)^2}
\max\left(\frac{81\beta}{2e^3},\frac{1024}{e^4}\right)
\le\frac{256}{e^4\beta(\log2)^2}.
\]

The three-color congruence keeps the score before the Haar row.
No coefficient containing the actual gluino-density source is
commuted between them. Equations (9), (19) and (20) follow with
the exact displayed retained transfer factor and original
complete-current denominator times `||T||_kin`.

The radial Laplacian in (12) has the original factor `1/4`.
Independent exact differentiation confirms every coefficient of
the fourth-order kernel polynomial (14). The two endpoint
integration-by-parts identities give the moments `3/(2 beta)`
and `15/(4 beta^2)` without restricting the radial interval.
The four absolute contributions to the second angular bound
are exactly

\[
15\beta^2+30\beta^2+15\beta^2+9\beta.
\]

Thus the positive-convolution Schur estimates (16)--(17) are
valid over the full representation spectrum. The differentiated
kernel itself need not be pointwise positive, and the note does
not assert that it is.

## 4. Scientific boundary

Each result above controls the precise written operator acting
on the actual full current. The original electric remainder
contains the additional complete source
`K^(1/2) vF_m^can[lambda_b^j(x)] K^(1/2)` between the score
and derivative in some of its orders. None of these theorems
removes that source, changes its two coherent orders, supplies
the necessary same-current thermal ratio after a factor is
removed, or bounds the whole ordered physical remainder.

The three papers state this distinction accurately. Their
quantitative improvements are mathematical contributions within
that declared scope, and are not the missing physical numerator
or admissible-mass proof. No interacting integral was executed
by this reviewer.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
