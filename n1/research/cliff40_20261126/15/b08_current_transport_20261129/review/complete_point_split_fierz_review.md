# Distinct review of the full point-split Majorana cubic

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/electric_estimate`.
Immutable input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

**Accepted at its exact algebraic scope:** the full Wilson derivative,
complete four-direction Fierz identity, exact covariant-difference
rewrite, complete nonzero point-split polynomial, and narrowly stated
finite pointwise-multiplication obstruction. No physical current-relative
smallness, integrated sign or construction credit follows.

## Original Wilson signs and complete source order

I checked the two oriented hopping terms against the immutable
`current_and_ward.md`, equations (2), (18), (19). Differentiating the
forward adjoint transport gives `ad(T_j) Ad(U)`; differentiating the
incoming inverse transport in the frame at the central site gives its
negative left adjoint action. Both endpoint blocks of the complete
Majorana skew matrix contribute the same exterior bilinear. This
cancels the original one-half hopping coefficient and gives exactly
the negative forward and positive backward terms in the manuscript.

The order of the outer Majorana row and the complete bilinear, and
the Ward coefficient `g^2/4`, agree with the original action variation.
The temporal shift includes its original spin-structure sign.

## Full Fierz identity and nonzero original remainder

The color-antisymmetric product of three Grassmann Majorana rows is
symmetric in its three spinor positions. The full cyclic Clifford
identity therefore cancels the coincident polynomial only after all
four directions are included. Adding and subtracting the original local
field in both transported rows leaves exactly the covariant differences
in equation (4). No lattice neighbor is identified with the central
field in that equality.

I independently checked the basis-independent coefficient-square
calculation. For each directed neighbor, the three unordered pairs
of distinct central colors contribute

\[
3\left(2\cdot4\cdot8+2\cdot8\right)=240.
\]

The positive cross term follows from the Grassmann interchange and
antisymmetric color interchange together. Distinct neighbor supports
have distinct exterior monomials. Thus the complete nine-site polynomial
has coefficient-square sum

\[
8\cdot240=1920,
\qquad
\left(\frac{g^2}{4}\right)^2 1920=120g^4.
\]

This is an exterior-coefficient calculation, not a physical thermal norm.
At identity gauge links the original complete clover curvature vanishes
while this polynomial does not. The resulting obstruction is therefore
valid for finite pointwise multiplication factors through the original
chi or its shifts. It excludes neither derivatives acting on chi nor
integrated equations of motion, Ward identities or source contacts.

## Exact verification and review scope

I replayed the author's complete checker with `--check`. All four primary
groups and 149 exact assertions passed. The analytic acceptance in this
review concerns the Fierz and full Wilson-cubic groups, containing 28+57
of those assertions. The first two groups have the separately attributed
density-form review. The author’s four groups are counted once globally.

The program checks the entire 256-entry cyclic Clifford tensor, all
24-by-24 two-endpoint skew matrices for every original color, direction
and orientation, and all four output polynomials on 108 independent
Grassmann generators. It agrees with 273 monomials and square sum 480
in each complete output. Those 108 generators are the full support of
this local raw polynomial; the other lattice sites are spectators,
not discarded fields in a physical integral.

I additionally reversed each of the eight neighbor-supported
polynomials separately and verified the unchanged square sum. This
includes each individual temporal seam placement and does not require
both temporal neighbors to cross one seam. These eight auxiliary review
controls add no primary group or assertion count.

The root suggested checking the full four-dimensional Fierz identity
and retaining directional Gauss terms before this result was derived.
The explicit Wilson derivative, complete polynomial calculation and
proof were authored by `/root/electric_estimate`. This review is a
distinct internal AI verification of that derivation; it is not an
external human review or a formal proof-system certificate.

All eight input dependencies were checked against the actual input
tree and local hashes. Frozen author bytes remain unchanged. The
adjacent receipt binds this review and its exact accepted files.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
