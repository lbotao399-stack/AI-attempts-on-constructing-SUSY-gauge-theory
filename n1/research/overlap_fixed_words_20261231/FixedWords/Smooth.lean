import FixedWords.Cut
import FixedWords.Time
import FixedWords.Box
import FixedWords.GramWords
import Recon.Proof.OrderedKernel

/-! The ordered kernel from fixed-word estimates via the existing kernel and rotation theorems. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeDag.FieldNodes Recon.Smooth

theorem kernel {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} {o : Selection P.R → Ops}
    (h : Basis P.R z D) (seam : SeamTranslation D) (mesh : LatticeTranslation P.R) (rot : WordRotation P o) : OrderedKernel P := by
  have far := far_limits h seam mesh limitMulti
  have tk := time_kernel h mesh contraction (gram_generators h) far (smooth_cut h)
  have tc := cut_time h mesh (smooth_cut h) tk
  exact orderedKernel_of directions extend (cutDecay cutDeriv) kernelOfDecay glueLater limitMulti
    (bounded_limits h) (turnCut rot tc)

end FixedWords

#print axioms FixedWords.kernel
