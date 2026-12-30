# `ChargesFromLabels`

The supercharges of a limit theory exist, from the variations of the labels alone. Proved: `Recon.chargesFromLabels` (`Recon/Proof/ChargesFromLabels.lean`).

It is split in `Recon/Stmt/Charges.lean`, composed in `Recon/Compose/Charges.lean`. On combinations of words the charge is a formula, the variation. The two variations are minus
adjoint to each other (`VaryAdjoint`), and their anticommutator is a combination of the momenta (`VaryAlgebra`). So the variation is bounded by one power of the energy (`VaryBound`)
and extends to all smooth vectors (`ExtendVary`). The commutator with a field and the adjoint extend by density (`VaryRule`, `AdjointAll`).
