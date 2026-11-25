# W2 bare footprint geometry versus the W5 rooted support price

**Independent check, not a marked-chart acceptance.** Inputs: the side-9 whole-cell collar construction in this directory; [W2 Wilson/Gram stencil and route](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md#L34-L101); [October W5 Eq. (8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L152-L169), [Eq. (17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L242-L258); [explicit original label requirements](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L100-L139).

## What is counted

Use seam-free coordinates, translate by three sites along each axis, and take the central 3^4 core of each side-9 patch P. The inverse source x ranges over its 81 core sites. The corresponding collar operator has target y in the outer one-hop set C. Each collar site has exactly one nearest neighbour inside P. The footprint P plus this one y is a **safe structural superset** of the fine site/endpoints read for its bare residual summand, assuming the Q transports used on each complete cell stay in that cell. It is not a minimal-dependence theorem, and does not yet include source insertions or coarse transports in the actual tagged law. The full potential footprint P union C has 12,393 sites. Counting a site or bond as eligible to hit a bare summand does not establish that its exact coefficient depends nontrivially on that read.

- A fine site belongs to 81 interior patches under the three-site translations, plus 27 collar patches per coordinate whose residue is 0 or 2. The total runs from 81 to 189.
- For a positive bond with tail x, an axis-coordinate residue of 2 means 54 interiors plus 54 crossing positions; residues 0 and 1 have 81 interiors and no crossings. Thus at most 108 different translated patches are relevant for such a possibly read bond before additional reads. This is a geometric incidence, not a bound on derivatives.
- A patch has 5,832 outlets. If one keeps separate ordered pairs (x,y) at site-block level, with footprint P plus the corresponding y, the number of these structural labels hitting a site is 81 times (81 times 5,832 plus the number of collar patches). This ranges from 38,263,752 to 38,272,500. Counting rather than weighting that many transitions is not a substitute for the entrywise matrix. These are candidate *bare transition labels*, not presumed original gas labels.

## A necessary quantitative ceiling for a W5 activity

Set M=(2B+1)^4, C_i=coverNumber(B,X_i), where X_i is the **actual fixed support** for an original W5 label, and let b_i be its complete norm majorant. Eq. (17) implies, for each label independently,

```text
b_i exp((a+delta) C_i) <= gamma < delta/(4M),
b_i < exp(-a C_i)/(4 e M C_i) <= 1/(4 e |X_i|).
```

The first inequality uses any root in the nonempty X_i and the second optimizes delta exp(-delta C_i) at delta=1/C_i. The final bound follows from Eq. (8) and a>=0. It is only a necessary condition: δ must actually be shared across the original complete chart, and every label hitting a root contributes. If an original label has to contain the entire structural footprint P plus an outlet, this crude necessary ceiling is about 1.402e-5; if it has to contain P union C, about 7.422e-6. It does not follow that either support occurs as an original W5 label, nor that a bare transition of larger amplitude violates W5. W5 majorants include couplings, normalization, the original conflict relation, tagged insertions, prescribed regularity, and the complete norms. Further grouping can help or hurt only if it preserves the actual signed gas identity with validated complete supports.

For reference, the literal connected cover of P plus any one outlet in this geometry has C=6,562 at B=0; C=2 at B=4 (a single radius-4 ball is too short in the outlet direction; the centered interior ball and its shift one site toward the outlet form a cover); C=1 at B>=5. For P union C, C=12,393 at B=0 and C=1 at B>=5. These examples are seam-free exact covers, not estimates of the unknown actual chart.

**Reproduce:** `python3 hit_footprint.py` (Python standard library). It checks all 81 residue classes, 23,328 interior and 5,832 crossing bonds, and exact incidence formulae. The printed ceilings are floating displays of the symbolic necessary bounds. Eq. (17) remains unpaid for the actual marked chart; conclusion scope is only bare geometry and the conditional bound.
