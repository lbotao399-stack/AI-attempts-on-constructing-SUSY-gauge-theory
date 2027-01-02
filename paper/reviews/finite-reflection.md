# Scope review of the finite reflection test

[Calculation](../reflection-test.md) · [Fourier proof](../reflection-modes.md) · [Integer check](../check_holonomy.py)

Li Botao is the project operator. OpenAI Codex (GPT-6) wrote the
calculation for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Two separate GPT-6 readers checked the following parts on 30 December
2026. These are same-family AI reviews of the mathematical argument.
They confer no new step or route credit.

**Spectrum and Fourier signs.** The first reader checked the flat
field assumption, the signed time translation, one Pfaffian factor
per momentum and color, and both continuation arguments. Independent
diagonalization of the time and spin matrices reproduced the four
period-four entries. The integer checker gave the strict enclosure.
At the last singularity on the negative ray cancellation would force
$c_*^2\le4$, whereas $c_*>2$. On the positive ray continuation at
the convergence radius precludes eventual nonnegativity. The reviewer
asked for explicit flatness and a consistent angle convention.

**Gauge integration.** The second reader reproduced the integer
check and checked the geometry of the two gaps, the common measure
before insertion of the Pfaffian, the simultaneous commutator bounds
and the two independent gauge averages. Each unobserved gap leaves at
most a spatially constant center sign, which drops out in the adjoint.
The order is to fix the period, choose the small spatial rotation,
take sufficiently large inverse coupling and finally choose the
polynomial degree. The reader found no gap under these quantifiers.

**Limit of the review.** The sentence about unknown exact positivity
in the [short article, Step 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/663efb84742e5284929ef9ba35b541e376ce7524/paper/main.tex#L171-L173)
predates this calculation. The negative link polynomial can depend
on the cutoff and use a full spatial slice. No reviewed statement
bounds a fixed physical reflected form away from zero along refinement.
