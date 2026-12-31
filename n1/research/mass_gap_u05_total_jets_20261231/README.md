# Total derivatives on the original SU(2) label space

A local field can be differentiated in two ways. Translate its
classical expression and differentiate the result, or differentiate
the test function and change the sign. The first operation acts on
a quotient by **all smooth field identities**. The second acts on a
list of derivatives in a lattice coefficient table. Can one choose
the tables so that these operations agree in every word?

**Yes on the entire part of positive gluino degree.** This directory
constructs a single reflection and parity covariant prescription in
all dimensions. At every cutoff it has a linear decoder recovering
the label with its pure gauge part removed. One can also retain a
given compatible assignment on pure gauge labels. The proof
isolates the remaining classical question for making *arbitrary*
independent choices there.

The five statements are packaged in [`Claim`](Result.lean#L76) and proved by
[`verified`](Result.lean#L78). Each assertion can be read separately.

| Question | Main result | Scope |
|---|---|---|
| Can the classical derivative be defined on equivalence classes? | [`classical_law`](Result.lean#L35) | Four commuting operators, reflection signs, cost one unit of dimension, no polynomial torsion |
| What follows from the exact coefficient rule? | [`derivative_law`](Result.lean#L42) | The derivative leaf for every smooth realization, with identities already valid at finite volume |
| Where can a relation prevent a prescription? | [`column_law`](Result.lean#L51) | All obstructions can be represented by pure gauge currents |
| Can one keep an existing gauge prescription? | [`extension_law`](Result.lean#L60) | A necessary and sufficient rule for that part, and uniqueness after the remaining independent inputs are fixed |
| Can the construction be used without such input? | [`recovery_law`](Result.lean#L69) | An explicit kernel on coefficients, a left inverse on positive gluino degree, and a nonvanishing singlet coefficient table |

For example, the color singlet made of the two gluinos of spin
components 0 and 1 has a nonzero coefficient table for every $i,N$.
For its derivative the prescription moves a derivative onto the
test function with a minus sign in *any* chosen slot. This equality
holds for ordered and ordinary words even when the supports meet.

**Physical boundary.** A classical decoder sees the coefficients
before evaluation on the links and before gauge and fermion
integration. It provides no lower bound for an interacting
correlation matrix. The other lattice estimates must hold for the
same choice of fields. Neither a mass gap nor a numerical change in
[the XuGap rubric](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_formal_20261227/COMPLETION.md) or
[the U1 diagnostic](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_h1_u1_progress_20261228/README.md)
follows here.

## Reading order

1. [Setting and quantifiers](task.md)
2. [Classical differentiation and the SU(2) cancellation](classical.md)
3. [Why a polynomial in the derivatives has no kernel](fourier.md)
4. [Exact insertion at finite cutoff](profiles.md)
5. [Extending prescribed values through the filtration](extension.md)
6. [Eliminating the positive gluino part of every relation](contraction.md)
7. [Pure gauge data, normalized inputs and recovery](recovery.md)
8. [Independent finite checks and failure cases](checks.md)
9. [Reproducing the Lean build and kernel audit](replay.md)

Research by OpenAI Codex GPT-6 `/root` under Li Botao, 31 December 2026.
