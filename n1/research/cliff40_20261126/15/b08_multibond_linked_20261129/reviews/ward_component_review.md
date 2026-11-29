# Independent review of the full-slice Ward component

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/multibond_acceptance.
The reviewer did not author the proof or verifier. This is internal
AI review, not external human refereeing or formal proof certification.

Input PR #214: 5be18345136d54ed9076afb64c3822e7cf10fec5.
Reviewed component:
ward/full_slice_plaquette_circulation.md,
ward/verify_full_slice_plaquette_circulation.py and
ward/full_slice_plaquette_circulation_checks.json.

**Decision:** accept the stated exact full-slice regrouping and the
polynomial obstruction to replacing its actual paired force field
by a pure gauge-gradient. No signed relative estimate, physical
numerator sign, admissible mass or original scored leaf is proved.

## Algebra and physical identity

I checked equation (3) using the three original fundamental generators.
The outgoing coefficient has the scalar trace difference on the
endpoint sum and the positive epsilon term on the endpoint difference.
Transporting both indices of the incoming right derivative reverses
the epsilon coefficient and preserves the scalar coefficient. Both
independent endpoint sources are therefore required. This finite
reindexing exchanges no odd factors.

I compared equation (4) with both original force identities in the
PR #212 source. The long-curvature scalar factor is unchanged.
The complete force coefficient is plus \(2I_2/I_1\); differentiating
the original density supplied its inherited second minus sign.
The first term of (4) is the complete current, as required by the
identity between the native mark and the linked mark. Adding its
electric part to the native adjacent subtraction reproduces
PR #214 equation (9), leaving the magnetic complement intact.

The force is one even source factor. Its gauge part contributes the
two-gluino pairing and its full Wilson bilinear contributes the
four-gluino pairing with the opposite current. Neither source map
is factored into separately mapped odd fields. The original disjoint
time bands exclude an omitted derivative of the opposite current.
All remaining gauge integrations can be performed on the finite
regrouped equality without a positivity assumption.

## The four-edge circulation

I independently differentiated the complete ordered plaquette word.
The two positively oriented occurrences carry positive insertions.
Each inverse occurrence carries its own negative sign; the third
insertion has the displayed conjugation by its preceding ordered
path, and the fourth reduces to the base insertion by the auxiliary
color trace alone. No physical Fock factor is cycled.

Regrouping the complete spatial force over plaquettes gives the
common coefficient \(-\beta I_2/I_1\). Each edge retains its own
temporal scalar factor, Clifford contraction and endpoint
coefficient. The full fermion force simultaneously retains the
coefficient \(I_2/I_1\). Neither signed term is discarded or
bounded separately.

A genuine endpoint gauge variation telescopes around all four edges
to a base commutator whose auxiliary color trace vanishes. The
actual coefficient is not generally such a variation. In the
displayed original-lattice assignment all other bond coefficients
vanish, while the complete selected spatial-action derivative is

\[
\beta L_e^k\sum_{p\ {\rm spatial}}
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}W_p\right)
=-\frac{\beta}{2}\delta_{k3}.
\]

The actual force-weighted result is consequently the nonzero
polynomial in equation (11), with coefficient
\(\beta I_2/(3I_1)\). The final version includes this beta factor
explicitly. It is not an integrated physical lower bound.

The construction uses four distinct incident plaquettes at every
admitted period. Reversing a canonical plaquette orientation
reverses both required signs. Gamma_0 gamma_i is invertible on
the complete original spinor space, and the two endpoint gluinos
are independent. Thus the displayed polynomial cannot vanish
identically. This rejects that proposed exact pure-gauge removal;
it does not reject a cancellation after the other gauge
integrations, four-gluino term and complete opposite current.

## Contact scope

I checked both epsilon contractions in equation (12). Their
coefficients are respectively plus two and minus two, and only
their sum vanishes. The final note correctly limits this result
to the adjoint color algebra. It does not assert a new complete
Haar--Berezin change-of-variables theorem for an odd field-dependent
parameter. Temporal gauge-force terms, temporal fermion hoppings,
transported-source derivatives and parameter contacts remain
required in any such proposed application.

## Independent replay

I read the entire verifier, then executed it with Python's isolated
and no-bytecode flags. The one expected receipt write was intercepted;
no author file was written. The complete generated receipt matched
the author's frozen receipt byte for byte. The before/after hashes
of all three component files were identical.

All four primary groups passed: paired coefficients and transported
right derivatives; four ordered plaquette edges and genuine gauge
telescoping; the full beta-weighted action witness at periods 36 and
39 in all three spatial directions, in the bulk and across seams;
and the two nonzero parameter-color contacts. Replay adds zero
new groups to the author's four.

The finite coefficient and geometry checks do not evaluate a
physical gauge integral, the full Pfaffian or an all-period limit.
The written finite-sum identities and admitted-period support
argument establish exactly the scope stated above. The inherited
source matching and selected-bond integration were not rerun.

The complete original denominator, both unequal arcs, the two
conjugate placements with factor one half, and all electric/magnetic
interference remain. The whole linked signed ratio at
\(\beta_N=4\log N\) is still unbounded by this component.

Signed: ChatGPT, GPT-6 Astra Pro, /root/multibond_acceptance.

