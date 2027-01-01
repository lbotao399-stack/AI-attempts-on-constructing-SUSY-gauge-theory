import B7ActualOldTwoHopShiftCompression432
import B7ActualOldNativeDoubledNodeAP432
import B7ActualOldAuthorActualAdjointMultiplication432

/-! Exact actual old raw 2n field and target odd node spin-side n.
Finite operator reentry, not a comparison of all-site overlap measures. -/
noncomputable section
open Matrix Complex
open scoped Matrix
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldTwoHopShift B7ActualOldAuthorColor
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

def centerLinks (U:Config (2*n)) : Config n := fun e=>
  U (siteNode e.1,e.2)*U (advance (siteNode e.1) e.2,e.2)

theorem old_shift_eq_hop {m:ℕ} [NeZero m] (U:Config m) (a:Fin 4) :
    shift U a = hop (A:=Fin 4) (fun x=>advance x a)
      (fun x=>spinSeam x a • oldAdj (U (x,a))) := rfl

theorem same_raw_two_hop (U:Config (2*n)) (a:Fin 4) :
    (shift U a*shift U a).submatrix (nodeMode siteNode) (nodeMode siteNode)
      = shift (centerLinks U) a := by
  rw [old_shift_eq_hop,old_shift_eq_hop (centerLinks U)]
  rw [compressed_two_hop _ _ _ _ siteNode_injective (fun x=>siteNode_advance x a)]
  congr 1
  funext x
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,siteNode_AP,←oldAdj_mul]
  rfl

end B7ActualOldNativeDoubledNode
