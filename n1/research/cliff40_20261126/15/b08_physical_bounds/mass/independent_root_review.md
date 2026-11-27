# Distinct internal review: complete mass-source derivatives

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.  
Author reviewed: separately tasked `/root/b08_connected_mass`.

**Accepted as explicit source-map bounds.** This is internal AI analytic
review and an independently executed exact finite replay. It is not
external human refereeing or formal proof-assistant verification.
The reviewer selected this task, required the polar-factor derivatives
and complete source degrees to be checked, and audited the proof and
code. The component author supplied their derivations and implementation.

## Analytic audit

The matrix in equation (3) is the full conjugation matrix of the pinned
local-source theorem. Its block order is required by the annihilator/
creator convention. The two triangular factors are adjoints, and their
inverse norms are at most four; congruence of the positive diagonal
blocks gives equation (4) on arbitrary compact gauge links. The
functional calculus of the complete positive Fock conjugation then
gives its exact inverse-square-root action on every linear field.
No physical state or source coefficient is omitted.

Equations (7)--(8) differentiate both diagonal blocks. The relative
positive bounds control the noncommuting first mark as well as the
positive second mark. In equation (14), inserting the Hermitian
relative first mark around the positive contraction
`S(S+uI)^(-1)` proves the stated inequality. This is a congruence
argument; it does not square a noncommuting order inequality.

The two positive integrals in the second derivative are each bounded
by `S^(-1/2)/(1+m)^2`. Their difference lies between plus and minus
that matrix. The same proof holds for a signed spatial mass profile:
its lower second derivative has the full ordered product
`2 B^(-T) H^T B^(-T) H^T B^(-T)`, and the relative middle Hermitian
matrix occurs twice. Thus a uniform direction costs no sum of
individual site norms in the explicit source map.

I checked all three integer comparisons in (19). The direct product
of two first-row prices gives the constant29; squaring the already
rounded constant6 would unnecessarily replace it by36. Ordinary product
differentiation gives `r` first marks, and `r` second marks plus
`r(r-1)` ordered pairs of first marks. Together with the original
Majorana/coherent normalization this yields (20), including the linear
prices6,11 and cubic prices18,207. Every coherent half, creator order
and contact is retained. The uniform coincident-contact derivatives
have signs `+B^(-2)` and `-2B^(-3)`, and the profile replacements keep
their noncommuting order.

Equation (22) is a slice-by-slice exact density identity. The proof
correctly keeps arbitrary strip-dependent gauge coefficients outside
any invalid single-slice commuting-multiplier assertion. Differentiating
the complete physical word also differentiates its density and kinetic
factors; those terms are not bounded by the explicit row prices.
The scope distinction in Sections4--5 is mathematically necessary.

## Code inspection and independent replay

The finalized command actually executed by this reviewer was

```sh
python3 -I -B verify_polar_source_mass_derivatives.py --check
```

Observed result:

```text
PASS: 25013 declared checks; exact rational full-mode derivatives and complete finite-field source coefficients.
```

I read the complete verifier. It constructs the positive density and
square root, with both ordinary derivatives, on each entire four-state
pair. Nonreal pairings and noncommuting profile directions are present.
It forms their complete six-mode density and checks all six differentiated
intertwiners as exact rational 64-state matrix equalities. The signed
canonical anticommutators and ordered product derivatives are explicit.

All 4096 coherent coefficients and both derivatives are additionally
checked over each of the two declared finite fields. Complex conjugation
uses the conjugated rational coefficients, not merely matrix transpose.
The modular products reduce after each 64-by-64 multiplication; their
integer accumulators fit within the chosen signed64 representation.
These are complete finite-field equalities, not rational certificates
for all4096 source coefficients and not physical Wilson integrations.

The frozen-polar negative controls are evaluated in the complete
two-mode, four-state subfixtures. Their squared Hilbert--Schmidt norms
are exactly `26/625`, `12493/78125000`, and `205946/2197265625`.
The force reviewer requested that dimension be explicit. I inspected
the author's final clarification: embedding with the identity on the
remaining four modes multiplies each squared norm by sixteen. That
clarification changed only the prose after the successful replay;
the verifier and certificate remained identical. The companion receipt
records the final proof and the replayed code/certificate identities.

## B08 scope

The volume-independent constants control explicit source derivatives
inside the original strips. They do not control the full connected
thermal mass response. The force component's exact relatively positive
transfer counterexample independently rules out that inference from
local order alone. A physical current signal estimate, determinant
margin, additive-mass matching, endpoint signs and admitted trajectory
remain necessary. No coupling theorem is claimed by this component.
B08 remains open; the accepted Wilson score stays40.
