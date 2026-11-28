# Independent review of complete local Haar transport

28 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_audit`. Author of the reviewed new
proof: `/root/ward_mass`. Input commit:
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

**Decision:** accept equations (2)–(18) of
`../current/local_haar_current_transport.md` within their stated full
operator and original-source scope. Equation (19), the actual current
energy limit, remains an unproved supplier. The complete Ward remainder
and the original tuning condition remain open. No score is awarded.

The exact reviewed proof SHA-256 is
`50105e8004662e81ce08fc589672b4caa4a6a631265adea99ba327c8f105c490`.

## 1. Density and Haar calculation

The imported canonical-density identity is balanced by the complete
invertible density factor. Its one-bond number and pairing derivatives
have trace norm four each: their complete two-endpoint, two-spin,
three-color matrices have exactly eight nonzero singular values, all
equal to one half. The complementary occupation sum costs four, and
the Hermitian pairing expression costs half its antisymmetric trace
norm. The result is exactly `6/(1+m)` for one bond. Unitary equivalence
of the two density-balancing conventions gives the selfadjoint middle
operator used in (2). Both Loewner signs follow.

The original adjoint center symmetry permits the representative with
relative SU(2) class angle at most `pi/2`. With generator normalization
`-i sigma_j/2`, its path length is at most `pi`, so the integrated
comparison factor in (3) is exactly `exp[6 pi/(1+m)]`.

The four spatial staples give `0<=q<=4 beta`. The full normalized Haar
cap calculation is

\[
\frac2\pi e^{q-1/2}\frac{25}{36}
\frac{(1+q)^{-3/2}}3
=\frac{25}{54\pi\sqrt e}e^q(1+q)^{-3/2}.
\]

This proves the maximum/mean factor in (4), including `q=0`. Integrating
the full operator density comparison against the positive scalar Wilson
weight proves (5); replacing the operator density by a scalar fermion
determinant is not part of the argument.

## 2. Operator ordering and normalization

Single-link left translations commute with the complete central product
convolution. In the kinetic-centered presentation their unitary average
therefore replaces only the multiplication density. The result factors
as `K_e` times the transfer on every other link and the entire Fock
space. Norm contraction holds on the full kinematic space. It gives (7)
with the retained full norm `||T||_kin`.

The same density inequality is uniform in all unaveraged links, so its
successive positive averages multiply the comparison factor exactly
`3N^3` times. The final averaged operator is the full convolution times
a positive full-Fock matrix. The same norm contraction gives (8).
Operator monotonicity of the logarithm, regularized by positive scalars
and passed to quadratic forms, gives (9) without assuming commutation
of the density with the convolution. The resulting inequality controls
the kinetic logarithm on every vector where the transfer-logarithm form
is finite.

No equality of the physical and kinematic top eigenvalues is used.
Applying the established polar unitary simultaneously to the transfer
and every complete marked column is required throughout. A bare
fundamental multiplier in this kinetic presentation is not, solely
by this estimate, the transformed full physical Ward insertion.

## 3. Complete link products and the coefficient five

For each orientation, centrality makes the complete convolution commute
with its matrix-valued conjugate by the fundamental link. For example

\[
K^{-1/2}U_eK^{1/2}-U_e
=U_e\left[(U_e^\dagger KU_e)^{-1/2}K^{1/2}-I\right].
\]

The bracket is selfadjoint because its positive factors commute. Its
square is exactly the first product in (13). The opposite half power
and the reversed link give the other three products in precisely the
same full-space algebra. Both complete adjacent representation branches
remain, and a branch-wise triangle inequality is unnecessary.

The exact recurrence bounds the larger reciprocal adjacent ratio by
`1+2(n+2)/beta`. The inherited ratio estimate gives

\[
-\log(\lambda_n/\lambda_0)
\ge\frac{n(n+1)}{2(\beta+n)}.
\]

I independently checked the rational difference in (11). Multiplication
by its positive common denominator gives exactly

\[
6\beta^2n(n-1)
+\beta[n^2(n-1)+18n+16]+8n(n+2).
\]

It is `16 beta` at `n=0`, and all terms are nonnegative at every
integer `n>=1`. Thus the estimate covers every representation label,
both orientations and both half powers. It proves the coefficient
`5/beta` and residual `4/beta^2` in (14), rather than a finite-label
statement.

## 4. Actual current averaging and the remaining supplier

The exact original source is spatially summed, and the point-probe
normalization supplies the original `N^3` factor in (15). Its complete
four-output positive column density is invariant under spatial
translations and proper cubic rotations. The polar unitary is covariant
under those same operations. Every one of the `3N^3` link-logarithm
expectations is therefore equal. No spatial axis is exchanged with the
thermal axis.

The full product identity (16), followed by (9), gives the transfer
energy denominator `3N^6 Z_N c_2(t)` in (17). The fundamental tensor
identity contributes the explicit factor two on the left. Open charged
outputs are still measured in the full kinematic gauge space, with all
physical input states retained.

Equation (18) is the exact convexity bound for one removed positive
ordinary transfer step. The displayed ratio is an actual source-weighted
moment and retains its changed thermal word. It is not equated to an
unmarked partition ratio or to the original same-period current.

The result replaces the prior explicit spatial-volume loss and a
quadratic representation moment by a logarithmic local density factor
and the actual transfer-energy density. It does not bound that energy
density along the original running family. Even a proof of its limit
would still require composing the complete ordered Ward remainder,
including its other source and density derivatives.

## 5. Verification and contribution disclosure

I read the complete proof and checker and independently replayed

```text
python3 -B /workspace/scratch/453a03029434/tuning_completion_20261128/current/verify_local_haar_current_transport.py
```

The replay passed **6 scientific groups and 387 internal assertions**.
The full one-bond matrices are checked over exact rational and Gaussian
integer arithmetic. The Bessel and Haar sample checks use rigorous Arb
intervals; they are finite checks supporting, rather than replacing,
the all-parameter analytic proofs. The replay also checks seven exact
source Git blobs. No full physical gauge integral is evaluated.

My earlier temporal-clover commutator proof appears among the imported
sources. I do not count this review as independent review of that older
authored result. Here I independently rederived the four products in
(13) directly from central convolution and unitary link multiplication.
My separate short-time source-energy interpolation was authored during
this turn and is reviewed by the coordinator; it is not independently
certified by this review and is not needed for the frozen theorem above.

The canonical B08.3.3–B08.3.5 acceptance conditions, original physical
law and score remain unchanged: `2021/50=40.42`.
