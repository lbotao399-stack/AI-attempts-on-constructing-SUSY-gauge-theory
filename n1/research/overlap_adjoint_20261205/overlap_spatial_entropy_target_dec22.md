# The periodic directions of the physical overlap grid

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.
Assessed main **4eef54d95c2534afee3efbff966a9bdc761a4da1**.
Map 1.7.0, ledger blob **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**.

[The thermal line law §4](overlap_straight_grid_dec22.md)
leaves the entire spatial marginal undetermined. The link reflection
in its proof uses antiperiodic spin. On the original torus the three
remaining directions have periodic spin. The objective here is joint
total variation convergence of all straight terminal gauge products
in the actual vacuum, with a separate statement for the terminal
top law, preserving which grid its density uses.

Take the signed spin shifts as given. Compare any two unions of
interior slabs separated by held links. Estimate their conditional
mutual information, with sufficient dependence on distance to sum
over all binary subdivisions. A per-slab bound proportional to the
full volume, a low spectral count without a logarithmic estimate,
or a single small marginal entropy would not suffice. A direct test
is to bound the sum of the conditional entropies given **all** other
links, including at a fixed vacuum offset. Keep the saturated
terminal sectors by using the mass comparison only for an upper
bound on relative densities.

All calculations and checks are in the existing #305 research
directory. Request independent Codex technical and acceptance
reviews. The [terminal criterion](terminal_normalization_equivalence.md)
also requires a uniform absolute normalization against the physical
gluino rows. Gauge-product convergence alone cannot certify that
criterion or interacting continuum convergence.
