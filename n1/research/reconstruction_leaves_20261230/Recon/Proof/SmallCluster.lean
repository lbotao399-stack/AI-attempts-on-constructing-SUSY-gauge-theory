import Recon.Proof.Built
import Recon.Proof.ClusterPair

/-! # The leaf `SmallCluster` follows from the leaf `ExpansionBound` -/

open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.RingSplit LatticeDag.Decay

/-- Two close fields of dimension three beside the stress tensor are smaller than the free size by a power. The hypotheses are the lattice facts, the choice of the limit,
the separated words and the bound of the operator product. -/
theorem Recon.smallCluster {P : Programme} {E : Euclid P} (lf : LatticeFacts P E) (chosen : Chosen P E) (words : SeparatedWords P E)
    (core : ExpansionBound P) : SmallCluster P :=
  Recon.Cluster.smallCluster lf Recon.closedLeaves chosen words core

#print axioms Recon.smallCluster
