# Finite-law registration between the native RG and the Paper target

Pinned author source: commit `302c2f812075e1f0d94c76617b6085bc389e34b0`.
Pinned native source: commit `986dd35e0c0c930b90b0cd5886fb066ff7126be0`,
with the recorded author SU(2) edits.

## Actual exact finite kinematics

The defining matrix group, normalized product Haar, doubled links,
physical Pauli color basis, invariant Majorana form, and admissible overlap
operator are related by the exact native maps in the preceding archive.
The plaquette and trace map preserves each actual oriented face. The
standard Wilson action on this group has the expected configuration
independent exponential factor under the target trace convention.

## Separate gauge-weight comparison

The target in `Paper.Target` (lines 31–44 and 250–258) quantifies one
fixed smooth cutoff (c), positive at the identity and supported in a
fixed admissibility neighbourhood, and uses the pure Wilson trace
Boltzmann weight multiplied by the product of this cutoff.

The actual top-scale density in `Paper.Flow.bareDensity` (lines 37–39)
uses a hard condition that all face chords are at most (t), and the
gauge exponent uses `basicP` from `YM.CF.Vale.Bob` (lines 13–14).
Writing (E) for the usual Wilson energy and (R_p) for the actual
one-face startup surplus, the implemented action is
```text
ren_B(U) = E(U) - (1 - B.direct) sum_p R_p(U)
basicP_B(U) = (ren_B(U) + ren_B(echo(U)))/2
```
The startup lemma `residual_price` in
`YM.Extra.WILSON_STARTUP.Face` supplies the genuine local order-five
small-field derivative estimate for this surplus. The preparation
constructs `direct≤1`, not equality to one. Even choosing direct=1
would leave the individual cutoff issue: the hard face indicator
has a discontinuity at a proper positive chord threshold, while a
product of smooth cutoffs is continuous. This is a statement about
the gauge-factor identity, not a claim about discontinuity of the
complete fermionic functional.

`Paper.Step13`, in the actual statement and `History.bare` proof,
identifies the top density with `capP` and this hard native law.
`Paper.Step24` constructs a smooth admissibility cutoff separately;
it does not identify the two laws.

## Proof work that supplies the missing registration

One option is to establish a startup theorem for the actual pure Wilson
and fixed smooth cutoff on the same native normalized RG hierarchy:
register the plaquette-local surplus in the initial regular interaction,
control the smooth cutoff transition as an actual large-field/source
term, and transport the same coupling tuning and local observables
through the exact recurrence. An alternative is a rigorous universality
comparison of these two physical finite laws, with volume-uniform
connected local estimates and the stated order of cutoff and period
limits. A pointwise small irrelevant action density by itself does not
bound the extensive difference of exponentials uniformly in volume.

This identifies the finite-law comparison needed by the fixed target;
the target and its score rules are unchanged.

## Existing startup donor and remaining matter transfer

The native `WILSON_STARTUP/Gas` already evaluates a genuine local pure
Wilson startup correction, and the archived rooted incidence and local
rate results give its smallness against the actual leaf budget. The
finite-product Haar face-boundary theorem in this packet also gives
almost-everywhere equivalence of the strict and closed face threshold
at fixed proper t. A fixed smooth cutoff still requires control outside
the hard domain. The native changeM determinant-line sea is distinct
from the target Berezin Gaussian. A configuration-dependent phase in a
pointwise normalized comparison cannot simply be discarded under the
gauge integral. The archived Majorana quadratic, exterior orientation,
and ordinary Gaussian transport identities establish a finite
algebraic component but do not establish that changeM comparison.
