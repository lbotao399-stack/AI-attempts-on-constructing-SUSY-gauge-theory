# `SmallCluster`

Two close fields of dimension three beside the stress tensor are smaller than the free size by a power of their distance.
Proved from the leaf `ExpansionBound`: `Recon.smallCluster` (`Recon/Proof/SmallCluster.lean`; the steps are in `Recon/Proof/ClusterPair.lean`).
Other hypotheses: the facts of the lattice (`LatticeFacts`), the choice of the limit (`Chosen`), the separated words (`SeparatedWords`).

The pair is a number plus one field `D(x, y)`, up to `|x - y|^δ`. The number is multiplied by the expectation of the stress tensor, which is 0. No field has a dimension
below 3, so the bound for the parts of `D` gives `|x - y|^(-4 + δ)` at the points of every shape (`pair_small`). With two test functions shrunk by `r` this is `r^(4 + δ)`
(`pow_of_points`), where the free size is `r²`; so the power is `2 + δ`, for `δ ≤ 1`. The words of `ExpansionBound` have the fixed field behind the pair, and the leaf has it
in front: every field is split into its even and its odd part, and these are exchanged up to a sign (`pow_front`).
