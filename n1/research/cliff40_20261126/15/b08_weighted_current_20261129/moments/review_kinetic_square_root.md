# Distinct mathematical review: full Wilson square-root rate

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/moment_control`. Human operator: Li Botao.
Scientific input `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed file: `../kinetic_square_root_rate.md`.
Frozen SHA-256:
`61d43ba9511166bce18decd95f274a969159d4b973f26d287f12ad69ddb9aeec`.
Author of reviewed proof: `/root`.

## Result

The exact all-representation square-root identity, the uniform
`2 lambda_0/beta` bound, all local clover constants, and the
displayed complete-current applications are supported. The
extra transfer half-power and `||T||_kin` normalization are
essential and remain explicit throughout the reviewed theorem.

## Full representation calculation

With the original `R_e^j U_e=U_e(-i sigma_j/2)`, conjugation
gives the complete spin-coupled Casimir in equation (2). The
original right Casimir commutes with that coupled operator.
The two total spins supply labels `n+1` and `n-1`, with the
inward channel absent exactly at `n=0`. Their dimensions sum
to `2(n+1)^2`, including the complete original left multiplicity.
Functional calculus therefore gives exactly

\[
\|[K_e^{1/2},U_e]\|^2
=\sup_{n\ge0}(\sqrt{\lambda_n}-\sqrt{\lambda_{n+1}})^2.
\]

The lower-channel differences reproduce the same adjacent pairs;
no representation multiplicity adds an operator-norm factor.

## Uniform scalar proof

The ratio Riccati identity has the exact coefficient `2k+1`.
Combining its nonnegative derivative with
`beta times derivative <= ratio` gives the two quadratic roots
in equation (7), with shifts `k+1/2` and `k+1` in the stated
directions. The resulting square-root difference has the factor
`1/(2 beta)` in equation (8).

For `beta>=2` and `n<=beta`, every inverse-hyperbolic-sine
argument is at most `5/4`, where its derivative is at least one
half. The exact summed logarithmic lower bound is
`n(n+2)/(4 beta)`. The elementary polynomial inequality
`(n+2)^2<=2n(n+2)+4` and the maximum `4/e` give
`[2/e+1/beta]/beta<=5/(4 beta)` exactly as displayed.

For `n>=beta`, the global lower bound
`log(x+sqrt(1+x^2))>=x/(1+x)` gives
`n(n+2)/[2(beta+n+1/2)]>=n/4`.
The exact scalar maximum yields `4/(e beta)<=3/(2 beta)`.
For `0<beta<=2`, the normalized squared difference is at most
one. These three regimes cover all original labels and prove
the claimed `min(1,2/beta)` bound. No asymptotic approximation
or finite list of labels is used.

## Weight, support and current normalization

The omitted-factor comparison is the new full-density theorem
in `weighted_local_transport.md`; this reviewer authored that
separate lemma. The review of the root's Bessel/coupling proof
above is a distinct derivation check. The proof explicitly
attributes the inherited local density comparison.

For four and eight matrix factors, the exact Leibniz rule and
triangle inequality give squared constants `2*4^2=32` and
`2*8^2=128`. Repeated bonds change the number of distinct
kinetic factors and hence both powers of lambda_0, which cancel
before replacing the local density factor by its displayed
four/eight-bond upper bound. This point is handled explicitly.

The full clover square contains 64 ordered products, each with
coefficient modulus `1/64`. The trace costs a factor two in
norm, so its squared constant is `4*128=512`. The intensive
spatial coefficient costs `4*3=12` in norm, hence
`12^2*512=73728`. These are the exact constants in equation (17).

The actual current application retains `beta>=4`, `t=N/3`,
`3|N`, `N>=36`, both thermal arcs and every output spinor.
Its auxiliary fundamental identity contributes exactly the
factor two in equation (19); the scalar formula has no such
factor. The substitution `beta=4 log N` gives the coefficients
`3 sqrt(6)` and `18432*6^12` in equation (21), with the unchanged
mass-dependent exponentials.

The complete fermionic quadratic companion is not replaced by
the scalar clover term. The readout's required extra half-power
and kinematic normalization are not canceled. The final stated
boundary therefore remains necessary: the full electric
source comparison, physical signs, tuned determinant condition
and scaled Ward-mass limit have not been proved by this result.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
