import FixedWords.Ward
import ChargeSquare.Rotation
import ChargeSquare.Original

/-! Recover spin and the square using only rotation comparison. The other short-distance estimates are not inputs to this stage. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem spin_square {E : Euclid P} (ren : OneMap.Renorm X D) (li : ListConditions n)
    (adj : AdjointIsReflection E D) (fields : LatticeFacts P E)
    (chosen : Chosen P E) (named : Named P n) (sup : Action.Supplied P)
    (w : Readings P E) (lr : Recon.Quarter.LatticeRotations E)
    (curr : Recon.Quarter.QuarterCurrent n) (stress : WardLabels.StressWard P)
    (half : Action.HalfMultiplet P) (rot : ChargeSquare.RotationComparison P) :
    CurrentSpinHalf P ∧ RSquareHalf P := by
  have cl := Recon.closedLeaves
  have B := built fields cl chosen
  have spin := ChargeSquare.spin_from_rotations lr B named curr (fun s e => by
    obtain ⟨_, _, H⟩ := half s e
    obtain ⟨k₁, k₂, k₃⟩ := Action.dims_of_names (B s) (named s) li.dims
    exact Recon.Quarter.J_dim_of_half H k₁.2 k₂ k₃) rot
  have mir := mirrorNames_of_list fields cl chosen adj ren named li.mirror.toMirrorNames
  exact ⟨spin, ChargeSquare.original fields cl chosen w.words w.odd w.ward WardReal.wardAtRealTime named
    Recon.chargesFromLabels Recon.totalFromCharge li.dims mir sup stress spin half rot⟩

end FixedWords

#print axioms FixedWords.spin_square
