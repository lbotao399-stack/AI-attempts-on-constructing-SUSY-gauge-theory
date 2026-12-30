import Recon.Compose.Smooth
import Recon.Proof.Directions
import Recon.Proof.LimitWords
import Recon.Proof.Extend
import Recon.Proof.CutDeriv
import Recon.Proof.CutDecay
import Recon.Proof.KernelOfDecay
import Recon.Proof.GlueLater
import Recon.Proof.Contraction
import Recon.Proof.GramG
import Recon.Proof.CutSmooth
import Recon.Proof.TimeKernel
import Recon.Proof.TimeCut
import Recon.Proof.TurnCut

/-! # The leaf `OrderedKernel`, assembled -/

noncomputable section
open GoT LatticeGap LatticeDag Recon.Smooth LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes

namespace Recon

/-- **The leaf `OrderedKernel`.** Words with ordered times have a smooth kernel. The hypotheses are the bounds and reflection positivity on the lattice (`Leaves`), translations, and rotation
of the words in the limit. -/
theorem orderedKernel {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} {o : Selection P.R → Ops}
    (hA : Leaves P.R z D) (hS : SeamTranslation D) (hT : LatticeTranslation P.R) (rot : WordRotation P o) : OrderedKernel P :=
  orderedKernel_of_nodes hA hS hT rot directions extend (cutDecay cutDeriv) kernelOfDecay glueLater limitMulti limitBdd farBdd
    (fun hA hT _ _ far => timeCut hA hT (cutSmooth hA) (timeKernel hA hT contraction (gramG hA) far (cutSmooth hA)))
    fun rot _ time => turnCut rot time

end Recon
