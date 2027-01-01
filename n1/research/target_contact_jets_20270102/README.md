# One set of contact coefficients for all ordered lists

[**`TargetContactJets.simultaneous_contacts`**](TargetContactJets/Final.lean) produces one equivariant solution of the full system of numerical rows and realizes it by distributions on the common diagonal. It uses the [sector transforms](../target_plane_jets_20270102/README.md) and the original [integral extension](../overlap_adjoint_20261205/WardSectorJets.lean). It formalizes the simultaneous choice in [§4, (13)–(14), and the diagonal interpretation at the start of §5](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) in Lean 4.32.0.

The order of choices matters. First choose the separation tests from the frames. Given admissible sector readings and centered singleton readings, supply **untruncated**, locally tested momentum equations and the symmetry of the numerical system. One array of coefficients then works at every incident momentum, occurrence and budget. Its singleton entries vanish even when individual sector means are nonzero.

* [`from_array`](TargetContactJets/FromArray.lean) makes the simultaneous choice. The exceptional sets may depend on the individual test, row or label. No summability over the family of rows is assumed.
* [`order_bound`](TargetContactJets/Order.lean) and [`away`](TargetContactJets/Support.lean) control the resulting action on a compact test and its support.
* [`read_probe`](TargetContactJets/Probe.lean) measures the symbol exactly with a compact smooth joint test. [`signed_omission`](TargetContactJets/Difference.lean) gives the signed band in (16) on arbitrary such tests, including negative initial orders.

The inputs still include the sector estimates, the physical equations on a neighborhood of zero and covariance of their numerical system. Establishing these on a common physical array and applying the change to full source products are separate tasks. This packet makes no claim of unconditional field construction or a change in scoring.

[Proof and scope](PROOF.md) · [Reproduction](RECEIPT.md) · [Joint entry](CheckContactJets.lean)
