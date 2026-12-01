# Separate AI review of the joined source and mass estimates

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, root agent.
Date: 24 November 2026 (America/Los_Angeles). Issue #14; Wilson–Majorana.
The three new notes were authored by the separately tasked agents
`quartic_full_space_review`, `quartic_reference_review` and
`milestone_route_audit`. This review checks their new composition claims; it
does not claim independent authorship of the earlier PR71 sixth-order result.
AI review is not external human refereeing or formal verification.

## Decision and scope

The complete-degree determinant formula, the local magnetic mass-response
upper bound and the explicit compensated-input arithmetic pass at their
stated scopes. None establishes the interacting Ward-mass trajectory,
critical normalized hierarchy or complete next-input admission. The frozen
Wilson score remains 40/100.

## Complete-degree determinant

The exact Gram matrix in the reviewed PR80 proof permits an invertible change
of the entire annihilator column by `M^(-1/2)`. This retains all six coherent
coordinates per spatial site. The product of all annihilators and all
creators acquires total factor `det M`; the norm of the normalized product
is at most one by the canonical anticommutation relations and equals one on
the normalized transformed vacuum. The original complete Majorana coordinate
change has determinant of modulus one. Thus the source-order sign affects
neither the determinant factor nor its norm.

The transformed vacuum is a continuous gauge-covariant section, so invariant
scalar localization gives the physical norm `max_U det M(U)`. The existing
Wilson shift bounds give the two determinant inequalities immediately. The
complete exterior monomial has exactly one coefficient, degree `12 V_s`, and
one connected support of size `V_s`. Hence its coefficient norm is exactly
`exp(a V_s) h^(12 V_s)`, and the reverse-conversion lower factor is exactly
`exp(a V_s) [h^2(m+1)]^(6 V_s)`. This is a failure of a proposed uniform norm
implication. It does not show that the actual generated output fails its
norm bound.

The actual PR79 complete-degree/support convention and its radius condition
were checked against the pinned `exact_next_input_bounds.md`. The source
note's twelve-per-site factor and its distinction between a conditional
word representation and the endpoint triangle estimate are preserved.

The noncommuting complex-pairing replay was executed from this publication
directory. It verifies `det M=3`, squared source spectrum `0,0,0,9`, and the
source-order vacuum eigenvalue `-3`, exactly.

## Local magnetic mass response

The actual PR76 definition uses the vacuum-normalized two-gluino correlation,
without division by `g^2`. Its spatial magnetic color row has squared norm
`1-(tr U_p/2)^2<=1`. Each odd insertion is separately gauge invariant and
depends on spatial links at its own time. The charge matrix at the second
insertion preserves the row norm. Thus the improved PR80 linear bound
applies to each spinor entry; averaging the four entries preserves it.

The mass insertion contains exactly six two-row monomials at every spacetime
site. Applying the whole coincident source map gives a mixed four-row bound
`4/(m+1)^2` per term, hence `24 N^4/(m+1)^2`. The complete gauge-invariant
mass operator is assembled on each slice before applying the physical trace
bound; no colored term is substituted for a physical intermediate operator.
The scalar norm bound separately gives `|<Sigma>|<=6 N^4/(m+1)`. The exact
normalized mass derivative is their connected difference. Its triangle
bound is therefore exactly `30 N^4/(m+1)^2`.

The derivation applies to the specified local magnetic test for `m>-1` and
positive coupling, with distinct insertion times. It supplies an upper
response bound with explicit volume growth, and no sign or lower derivative.
It does not cover the electric-current and cubic-defect data in the complete
Ward condition. The separately attributed preparatory review correctly
retains the missing determinant lower bound and the two scope corrections
for PR75: `N>=6` at separation `N/3`, and a uniform window hypothesis for a
conclusion about an entire mass window.

## Reference and compensator budgets

The composition arithmetic was checked independently:

\[
3\cdot432^2=559872,\qquad
\frac{6}{216}\,559872=15552,\qquad
27\cdot15552=419904,\qquad
162\cdot559872=90699264.
\]

These numbers concern a compensating shift from zero by `1/216`, charged to
the unchanged old source-radius budget. They are not a universal upper bound
on a physical mass already included in a reference with no such compensator.
That scope qualification was made explicit during integration. The exact
constant-channel endpoints `-2/(433 b-1)` and `2/(431 b+1)` were verified by
substitution. They remain a channel diagnostic, not complete interacting
mass matching.

The scalar obstruction uses the already separately reviewed sixth coefficient
and the fixed-field physical Laplace theorem. It does not exchange Taylor
extraction with the weak-coupling limit. Neither stronger auxiliary fermion
gaps nor source-operator constants change that classical scalar coefficient.

The source audit originally verified all thirteen downloaded source blobs;
the acquisition manifest preserves their immutable URLs and hashes. The
published arithmetic replay is deliberately scoped to its exact rational
and symbolic identities and does not claim to download or verify those
source texts. The note links directly to the immutable sources.

Commands actually executed here:

```sh
python3 -I -B verify_saturated_metric.py
python3 -I -B verify_composition_arithmetic.py
```

Both passed. The analytic conclusions remain the written complete-source
arguments above, with their fixed input proofs and stated domains.
