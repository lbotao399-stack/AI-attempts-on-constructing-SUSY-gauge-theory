# Independent AI review of the complete gauge-density response

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/b08_force_signal.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, coordinating /root.  
Scientific parent: 7dba9ad120ce6151420eb2d4e7b653d873c5bbac.

## Decision and independence

**The analytic proof is accepted at its stated finite-density and
source-map scope.** The independent exact replay is recorded below.
This is an internal AI review, not external human refereeing or formal
verification.

I authored the separate signal component in this packet and the preceding
interacting time-smoothing component. I did not author the gauge-density
proof or its verifier. During review I identified its scalar-action
notation mismatch; the author corrected it before this final snapshot.
The reviewed proof now preserves the original weight exp(-S_W/g²) in
equations (14) and (17).

The mathematical statement concerns the full one-slice canonical density,
its complete coherent source maps, and the stated scalar action domain.
For the density comparison the imported assumption is m>-1; its B08
application and the rounded source constants use |m|<=1/2592. It does not
claim comparison of a noncommuting thermal product or a signed physical
Pfaffian.

## Complete density and pairing calculation

Differentiating every factor in F_m^can=EGE† gives the three terms
displayed in equation (4). In detail:

\[
G^{-1/2}\dot G G^{-1/2}
=\operatorname{Tr}(B_m^{-1}\dot B_m)I
-c^\dagger B_m^{-1/2}\dot B_m B_m^{-1/2}c.
\]

This follows by differentiating exterior powers after the positive
half-congruence. It requires no commutation of B_m and its derivative.
The determinant trace is essential: on every occupation sector it changes
the number-operator eigenvalue into the complementary subset sum.
Its absolute value is bounded by the full one-particle trace norm.

The annihilation quadratic and its derivative commute, so
dot E=-(c^T dot A_can c/2)E. Conjugation by G^(1/2) puts the pairing
matrix into exactly B_m^(-T/2) dot A_can B_m^(-1/2). The creation term in
equation (4) is its adjoint with the stated creator order. The common
polar matrix U=(F_m^can)^(-1/2)EG^(1/2) is unitary, so this congruence
is exact without freezing U.

For each singular-value pair of the complete antisymmetric pairing
matrix, its Hermitian quadratic operator has extremal eigenvalues equal
to plus and minus that singular value. The disjoint even two-mode terms
commute. Taking all such pairs gives exactly half of the matrix trace
norm for the full pairing sum. This is a norm statement on the entire
Fock space; no physical modes are removed.

The scalar, number, and pairing terms therefore give precisely

\[
\left\|(F_m^{\rm can})^{-1/2}\dot F_m^{\rm can}
                         (F_m^{\rm can})^{-1/2}\right\|
\le\frac{\|\dot B_m\|_1+\tfrac12\|\dot A_{\rm can}\|_1}{1+m}.
\]

## Original link constants and finite comparison

A changed adjoint SU(2) link has singular values
g|A_ell|, g|A_ell|, 0. The two distinct endpoint blocks and two canonical
spinor positions give

\[
\frac12\cdot2\cdot2\cdot(2g|A_\ell|)
=4g|A_\ell|
\]

for each of dot B_m and dot A_can. Their operator norms are both
g|A_ell|/2. Thus the full density price for one link is

\[
\frac{4g|A_\ell|+\tfrac12\,4g|A_\ell|}{1+m}
=\frac{6g|A_\ell|}{1+m}.
\]

The triangle inequality sums only changed links. The price is constant
along the stated path because the adjoint rotation is unitary. Scalar
integrating factors applied directly to the two Loewner inequalities
prove equation (10), even when the densities at different path points
do not commute. No ordering comparison of products is used.

## Full source derivative

I independently differentiated the complete triangular congruence for S.
After conjugating by its outer triangular inverses and by the inverse
square root of the diagonal factor, the diagonal blocks are

\[
B_m^{-1/2}\dot B_m B_m^{-1/2},
\qquad
-B_m^{-T/2}\dot B_m^T B_m^{-T/2},
\]

and the lower off-diagonal block is

\[
B_m^{-T/2}\dot A_{\rm can}B_m^{-1/2},
\]

with its adjoint above. The current value of A_can cancels from this
relative form; its derivative remains. The diagonal and off-diagonal
Hermitian block norms yield equation (11), with no omitted polar term.

The inverse-square-root resolvent then gives half of this relative
constant times ||S^(-1/2)||. Using the full bound
4 sqrt(max(7+m,(1+m)^(-1))) and the two per-link operator prices proves
equation (12). The exact integer inequality

\[
4\cdot18145<36\cdot2591
\]

gives the rounded first-row constant 6. Differentiating each of the r
ordered source factors gives 6r. Differentiating the actual coefficient
rows gives the separate second sum in equation (13). The coherent halves,
creator-order signs and coincident source ordering are retained. These
are full source-map estimates; propagation and density marks in the
thermal word still have to be handled separately.

## Scalar action and explicit domain

The corrected action convention is

\[
\frac{S_W(U)}{g^2}
=\frac4{g^2}\sum_p\left(1-\frac12\operatorname{Tr}U_p\right).
\]

For SU(2), each plaquette price equals ||I-U_p||²/2 exactly. The proof
assumes ||I-U_p||<=g at every affected initial plaquette. Telescoping the
complete four-traversal word gives its displacement at most
(g/2) times the sum of the traversed increments. The square-norm
difference then gives exactly the two coefficients 2 and 1/2 in
equation (16).

Each positive fine link occurs in six original plaquettes, and each
plaquette has four traversals. Therefore the complete incidence prices are

\[
2\cdot6=12,\qquad \frac12\cdot4\cdot6=12.
\]

This proves the corrected equation (17), with |S_W(U')-S_W(U)|/g² on
the left. The requirement is only on affected initial plaquettes; no
probability estimate for this domain or its complement is proved.
The right side can grow with the number of changed links.

## Independent exact replay

The independently executed command is

    python3 -I -B verify_complete_gauge_density_response.py --check

The independent replay completed with exit status zero:

    PASS: 39 named exact assertions; complete gauge-density certificate matches.

All reviewed proof, code, certificate and registry hashes were checked
again after completion and match the files read for this review.

I inspected the verifier. Its complete 64-state density comparison uses
a differentiated pairing exponential and a separate construction of all
924 complementary-minor positions, including every occupation degree.
The example has nonreal pairing and a noncommuting B_m direction. The
exact congruence identity checks all terms of the full relative density
mark, and the 12-by-12 source calculation checks the complete relative
conjugation derivative. The link tests retain both endpoint blocks and
both canonical spinors. The plaquette incidence tests use complete
period-three and period-six four-dimensional tori.

These finite checks verify their executed matrix and incidence identities.
They do not prove the arbitrary-volume analytic bounds by sampling and
do not evaluate the interacting Wilson gauge integral.

## Scope conclusion

The proof supplies complete local gauge-density and source-map responses
without an ambient-volume factor, and a full scalar-action price on its
explicit initial-field domain. It does not supply a relative bound for a
noncommuting thermal word, a physical determinant margin, connected
response at the B08 signal scale, endpoint signs, a tuned mass trajectory,
or milestone completion. The final reviewed proof, code, certificate and
source registry are pinned in the accompanying snapshot.

