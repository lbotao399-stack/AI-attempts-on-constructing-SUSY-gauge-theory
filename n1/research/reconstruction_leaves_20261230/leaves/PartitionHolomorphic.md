# `PartitionHolomorphic`

The partition functions `zA` and `zP` on a finite lattice are entire functions of the bare coupling. Proved: `Recon.partitionHolomorphic`
(`Recon/Proof/Partition.lean`). This is the routine part of the leaf `PartitionSize`; the bound on the partition functions is not proved here.

Only the Wilson weight depends on the coupling. The product of the weights is `exp(β s) c` with a bounded continuous function `s` of the links, so one
differentiates under the integral. If the remaining factor is not integrable, the integral is zero for every `β` by the convention of Mathlib. The proof
therefore says nothing about integrability.
