# Independent AI scope review of the coarse-link fold

Reviewed on 2026-11-24 by the separately assigned Codex mathematical-review agent. The research baseline for this review is Wilson PR #36 at commit 87d00813a98f6242ccf32d16198f39d3de8b7e2f. The two reviewed files have the following SHA-256 digests.

| File | SHA-256 |
|---|---|
| README.md | 6fe6016a941f4fda290e854725cd1c182c04ce774e2819da5c0da6d72315e121 |
| verify.py | 80ca31023ca281acb1f11b2bd58dda4a3ac242ac1c7178826bd67568870b82a5 |

I checked the product fold at ordinary and periodic edges, including the signed parallel edges on a two-cycle and the loop of a one-cycle. The image of each face retraces or is a patch plaquette up to conjugation and orientation. This proves preservation of the stated plaquette bound. The pullback gauge transformation agrees on every retained free color slot. The weighted first-derivative inequality follows by grouping preimage edges and using contraction of graph distance to the fixed roots. It does not estimate the derivative of the localization error.

For the compressed inverse estimate I checked that agreement on the labelled patch and row-local dependence remove all matrix differences involving sites within the smaller stated radius. Exponential conjugation uses the off-site Schur norm on **both** admissible endpoint operators. The resolvent identity then yields the two distance factors. The result is conditional on the specified inverse, hopping, and link-dependence bounds.

With Python 3.11.6, I ran <code>python3 -I -B verify.py</code> from this directory, exit code 0. The four fixtures tested 2,400, 1,280, 160 and 192 edges, respectively. They found 607, 100, 50 and 27 faces whose based transports changed by conjugation. The check uses exact noncommuting quaternion-subgroup data and enumerates every labelled edge and elementary square in each fixture.

**Acceptance scope.** I accept the geometric section of restriction for the stated plaquette domain and the conditional fixed-background inverse calculation. A fold may change topological sector or leave a more narrowly constrained interacting trajectory. The gauge-integrated Wilson coefficient still needs an oscillation estimate on its actual admissible fibers, control of all source contacts and shell errors in the required scale norm, and identification of the retained operators on the actual blocked theory. The fixed-background inverse calculation does not supply these C12/C13 estimates. Additional construction credit from this packet is **0 points**.
