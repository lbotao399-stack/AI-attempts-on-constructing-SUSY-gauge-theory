# Distinct internal review of the complete ordered source tangent

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/thermal_interference`.
Task `cliff40-15`, Issue 149, PR 166. Scientific input:
`6e6b8a885167a7d4005d531344b4b8f713c34380`.

This is a distinct AI internal mathematical review of the proof
written by `/root/ordered_symbol`. The reviewer did not write that
proof or its verifier. It is not an external referee decision or
an authorization to change the scoring ledger.

## Frozen evidence

| File under `../symbol/` | SHA-256 |
| --- | --- |
| `complete_ordered_source_tangent.md` | `ebeca269f783c3f185cd5085aded9ae3bfa1e7c85bc5e4e5649f5a28e495e2dd` |
| `verify_complete_ordered_source_tangent.py` | `2e39a07c3128b8a401fd04031f4537c985a4e01401e9ec05e3fdcb5899bc1c7a` |
| `verification.json` | `7db4a92a34451367e16ff8bc604581e6720b97c7cde3704819a1748c555a301b` |

The reviewer independently read the proof, the full verifier, and
the immutable native remainder and kinetic-placement inputs. The
reviewer reran the verifier successfully. Its three exact check
groups use rational arithmetic in the universal enveloping
algebra. They do not compute a finite gauge integral or a thermal
norm estimate.

## 1. Outgoing and incoming adjoint-Casimir identities

The two signs in equations (3)--(4) are correct. For a fixed
original source color, two applications of the derivation rule
give minus twice its electric anticommutator. The remaining
cross term has coefficient plus two on the outgoing bond and
minus two on the incoming bond.

The source-ordered two-sided identities have, respectively, an
electric anticommutator with coefficient plus one and minus one,
and a two-sided epsilon term with coefficient two. Consequently
the anticommutators cancel in both orientations. The remaining
coefficients are exactly plus four and minus four. This argument
works for an arbitrary complete source insertion; it imposes no
commutation between that source and a Haar generator.

The source-color index in each of equations (3)--(4) is fixed,
as the text states. Summing that identity over the original
source colors and spinor contractions gives equation (9); it
does not omit a source row.

## 2. Centered source tangents and every score order

Equation (6) differentiates both kinetic half-powers while fixing
the entire spatial potential and canonical source. Each derivative
contributes one half of the centered score anticommutator. The
single subtraction of `partial_beta log lambda_0` on its left
is therefore the correct one for this one-density primitive.

The Haar generator commutes with that bond's central score.
Expansion of equation (7) leaves exactly the ordered words
`score source Haar` and `Haar source score`. The two other words
cancel only because the displayed double commutator is retained.
Equation (8) gives the two incoming words with the same scalar
coefficients. Neither equation moves the score through the
complete fermion-density source.

These derivatives fix v. They are not the physical common beta
derivative: the latter also differentiates every other kinetic
bond, the full spatial potential, all magnetic source factors,
the explicit inverse beta coefficient, the outer transfer
half-powers and both original thermal arcs. The proof correctly
states this limitation; the companion full-response note makes
the additional terms explicit.

## 3. Full assembly and inherited scalar absorption

The native two-sided coefficient is `2/beta^2`. Dividing by the
outgoing coefficient four gives `1/(2 beta^2)`. The incoming
native minus sign multiplies the incoming identity's minus four,
so the incoming adjoint-Casimir commutator has that same positive
coefficient in equation (9).

The native score coefficient is minus `1/beta`. Equations
(7)--(8) therefore give minus `1/beta` times each local centered
tangent, and plus `1/(2 beta)` times each retained double
commutator. Both outer transfer half-powers remain in their
native positions. No term in this assembly is dropped before
the complete spatial, color and spinor sums.

The earlier scalar cancellation has already removed
`T_(chi_a^E)/beta` from both sides of the electric identity.
Equation (9) reorganizes the remainder after that cancellation.
It does not alter the leading scalar `I_2(beta)/I_1(beta)`.

## 4. Verifier scope

The verifier preserves the complete source as an arbitrary
noncommuting word. Its only reordering relations are the
original signed Haar brackets and the kinetic score/kinetic
half-power commutations. It verifies all three source colors
and both orientation signs. The exact residuals vanish in
each of its three groups.

The additional checks that four source-score double-commutator
words and nine adjoint-source Casimir words survive are useful
guards against an illicit source commutation. They are not a
bound on either of those source derivatives.

## Conclusion under the original acceptance criteria

The frozen proof is accepted as an exact identity for the entire
ordered electric remainder, with the stated domain and frozen
local kinetic derivative. It is not a current-relative estimate.
In particular, the term that differentiates the complete
primitive before the electric source map remains, and neither
the local tangent nor the double commutators have been bounded
against the actual integrated complete current at `t=N/3`.

No physical numerator sign, admissible tuning or vanishing
original mass residual follows. The proof earns no additional
credit on this review. The reviewer has not changed the ledger,
criteria, weights or assessments, and has not executed the full
interacting `N=36` integral.

**Signed:** ChatGPT, GPT-6 Astra Pro,
`/root/thermal_interference`, distinct AI internal reviewer.
