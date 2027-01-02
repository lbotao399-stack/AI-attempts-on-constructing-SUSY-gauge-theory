# Independent source crosswalk: cutoff supplement #3125

Reviewed exact head a28f627c485af51c3b42fdce1bd37ce26f5ed5a2,
README blob 5969d98929309f5755793776a1df31c982b92477; Transition
63dd8b57a6fb1fed741d24eb35736b7aede4ced2; Charge
e8db0bd66ee344f5f6fbeeb16cdd44a68b1b5db1; Separated
387cae68a4433c826e54c1c1d8c2f2c65191d144; Oriented
09022b8c22d71c6e293daa8861425d160bd71828. Source-level independent
review only, not fresh replay of the reported strict Lean receipt.

The supplement's all_sources uses actual self-adjoint projections
P,Q preserving the same unitary skew form C and paired oriented
filled frames. It proves the undivided Grassmann Gaussian identity
by exterior right derivatives, not by inverting the overlap. Its
top_state and paired_inner determine the fixed top coefficient
for every rank sector. Hence the literal ordered_cone statement
works on the admitted regular native field without requiring a
nonzero pointwise Pfaffian or equal ranks. This is stronger native
formal evidence than the older source-only LiteralWordOldFock.

The exterior generator is takeF i + coupleRow J i, exactly our
native raw L (constant adjoint pairing J). Charge.orderedAction
uses R=+i singleBridge^dagger (the outer minus of -i), and its
inverse W=-i singleBridge. Charge.source_charge establishes
    W^T K W=C_target,
    K=star(spotC)*((1-tickA)-tickA).
At the constant pairing and actual native reference upper
projection tickA, star(J)=-J and ((1-tickA)-tickA)=-Gamma, so
K=J Gamma. Thus, **using precisely the same phase**,
    R^T C_target R=J Gamma.
The literal raw additive mass -m/2 lambda^T C_target lambda
maps to -m/2 L^T J Gamma L, not a pure charged mass insertion.
An even quadratic is unchanged by the outer overall minus; do
not insert a second i factor or change the relative particle/hole
sign independently. The centered sum includes the same scalar
+6m per native site from the two -6 bilinear subtractions, with
the half coefficient. This agrees with the earlier exact local
mass-log ODE and its neutral mixed term.

Separated.wick_plain adds +6 in either bilinear using the
full chargeConj transpose wick and actual ordered parity.
Separated.mark_bilinear cancels that exactly against the original
-6; the strength single is unchanged, and separated site factors
do not have cross contractions. General colliding factors still
require the actual full ordered Wick. This is not an assertion of
plain multiplicativity of the centered map.

The supplement README reports 30 modules, 604 named proofs, standard
axiom union and independent checker closure. No native local replay
was attempted here. Its startup requires the displayed a.e. denZ
identity, actual source weight/region, positive partition and correct
field matrix parity. Native fitted even auxiliary mass transfer and
normalization comparison with the original selected full physical
history remain open, exactly as the supplement's own stated boundary.
No score or full history is claimed.
