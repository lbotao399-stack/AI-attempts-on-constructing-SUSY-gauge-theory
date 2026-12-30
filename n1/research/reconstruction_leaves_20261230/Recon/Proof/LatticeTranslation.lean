import LatticeMove.Correlation
import LatticeDag.Split.Fields.ATrans

/-!
# The leaf `LatticeTranslation`

It is `LatticeMove.corr_translate` of the package `lattice_moves_20261230`. The two names of the lattice vector differ by the order of the axes:
coordinate `μ` of a point belongs to axis `μ - 1` of the lattice.
-/

namespace Recon
open LatticeDag LatticeDag.Split LatticeGap

theorem latticeTranslation {tr : Trajectory} (R : Renormalization tr) : LatticeTranslation R := by
  intro i N k V f d hf hg
  refine LatticeMove.corr_translate R i N V (fun ν => d (ν + 1)) (fun j x => ?_) hf hg
  rw [shiftT_apply]
  congr 2
  ext μ
  simp [meshVec, LatticeMove.latticeVec]

end Recon

#print axioms Recon.latticeTranslation
