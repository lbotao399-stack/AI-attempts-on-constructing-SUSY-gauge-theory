# Distinct review of the native heavy-spin residual

2 December 2026. Human operator: Li Botao.
Independent reviewer: ChatGPT, GPT-6 Astra Pro, `/root/mass_bracket`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/actual_sign`.

**Accepted as an exact full-source reduction.** This is a distinct
internal AI review. It is not a sign theorem, score increment, external
human review, formal proof-assistant certificate or numerical evaluation
of the interacting gauge integral.

Reviewed file: `actual-sign-next/native_heavy_spin_residual.md`.
Reviewed SHA-256:
`e5ababf889f232faa564e4fd1f751ba291e18ecc1bb4d249c527584b49310bbf`.
No correction was required. Previously frozen compact proofs and
reviews are unchanged.

## Exact temporal factor and orientation

The original Wilson decomposition at mass minus one half has temporal
scalar part one half, plus all three original spatial Wilson–Dirac
terms. The covariant temporal shift is unitary on the full adjoint
spinor space including the antiperiodic seam, and it commutes with
the entire temporal Clifford matrix. Therefore

\[
\left(\frac{T_0+T_0^\dagger}{2}\right)^2
-\left(\frac{T_0-T_0^\dagger}{2}\right)^2=I.
\]

Multiplication of both complete temporal factors in the reviewed
equation (3) gives exactly `gamma_0 nabla_0^c-3I/4`. The sign of
the three-quarter term is correct. The full unitary combination
`(T_0+T_0^dagger)/2+gamma_0 nabla_0^c` proves the coefficient
norm at most `3/2`. Multiplication by its adjoint also gives the
reviewed positive square `5I/4-(T_0+T_0^dagger)/2>=I/4`.
These facts concern the temporal factor only; the complete spatial
operator remains in the residual.

## Entire cofactors and exact contacts

At invertible backgrounds,

\[
D_W(-1/2)^{-1}=(CD_W(-1/2))^{-1}C.
\]

For every finite skew matrix, each entry of its Pfaffian times its
inverse is a signed Pfaffian minor deleting the two associated rows
and columns. Multiplication by the fixed original charge-conjugation
matrix, and division by its fixed nonzero Pfaffian, preserve
polynomiality. Thus the reviewed equation (7) is an entire physical
two-source coefficient. The Pfaffian adjugate identity extends
equation (6) through singular backgrounds directly. No background
Pfaffian sign or inverse integrability is needed.

The contact factor has exactly the unshifted and the two adjacent
temporal supports. The original current insertions separated by
`t=N/3>=12` have no gluino-row contact on that support. Additional
fermion rows still require their full ordered Berezin contacts, as
the manuscript states and the original equation (13) prescribes.
Multiplication by the original compact Wilson weight and integration
preserve the entire cofactor identity at every finite coupling.

## Complete clover product and source scope

The reviewed equation (8) is the exact centered product rule: add
and subtract the unshifted curvature coefficient in each transported
product. The adjoint color transport preserves the contraction.
Curvature has periodic continuation and the gluino retains the
antiperiodic sign. No clover leaf or spinor row is removed.
The three-quarter Clifford factor remains on its stated side of
the curvature matrix; its electric and magnetic parts have the
different Clifford commutation relations stated in the manuscript.

I checked the original current and Ward equations (10), (13) and
(19). The Wilson insertion, full product/Bianchi/force defects and
the point-split cubic fermion term remain. I also checked the exact
ordered score equations (20)–(21) and the full uncentered color-trace
remainder (10). They retain the differentiated complete coherent
density/source and the electric current column. None is identified
with the unchanged full current column in the established gauge
moment estimates.

For the operator test in equation (9), the exact full spatial matrix
at a flat connection and momentum `(pi/2,0,0)` is `I+i gamma_1`.
Its positive square is `2I`, while the plaquette function is zero.
Thus this is a valid obstruction to domination of the bare spatial
Wilson–Dirac operator by plaquette multiplication. It does not rule
out a more refined estimate for the complete curvature-weighted
source; the manuscript does not claim otherwise.

The reduction correctly identifies the unresolved source-relative
estimate. The current-weighted kinetic and plaquette bounds proved
in `negative_mass_actual_current_moments.md` control multipliers on
the unchanged entire current at their stated cut. They do not by
themselves price the spatial gluino mark or the curvature-difference
and differentiated coherent source rows above. Hence the manuscript
correctly leaves the interacting endpoint sign and score unchanged.

## Independently checked source bytes

I fetched each source below independently through the GitHub connector
at repository commit `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`
and recomputed its Git blob hash from the complete retrieved bytes.

| Original source | Git blob SHA-1 |
|---|---|
| `n1/research/stage30_20261124/wilson/ward/current_and_ward.md` | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| `n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md` | `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7` |
| `n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/additive_sources/complete_color_traced_remainder.md` | `82d971e5d800ed2eab2121ef6b3b9adf6c194d92` |

All three hashes match the manuscript's immutable source references.
