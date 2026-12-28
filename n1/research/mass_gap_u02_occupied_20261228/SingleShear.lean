import XuGap.ContactShear

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The elementary even factor shifts two source coordinates
-/

variable {I : Type} [Fintype I]

theorem pair_remove (t : ℂ) (u v z : Test I) (a : Bra I) :
    sourceAction (factorPair t u v) (remove z a) =
      remove z (sourceAction (factorPair t u v) a) := by
  rw [act_pair,act_pair,map_sub,map_smul,remove_anti v z,map_neg,remove_anti u z,neg_neg]

theorem remove_bias (t : ℂ) (u v f : Test I) (a : Bra I) :
    remove (t • kick u v f) (sourceAction (factorPair t u v) a) =
      t • remove (kick u v f) a := by
  rw [map_smul,LinearMap.smul_apply,act_pair,map_sub,map_smul,kick_repeat,smul_zero,sub_zero]

theorem pair_shear (t : ℂ) (u v : Test I) :
    Shear (factorPair t u v) (fun f => t • kick u v f) where
  empty := by rw [act_pair,remove_empty,map_zero,smul_zero,sub_zero]
  contract := pair_remove t u v
  field := by
    intro f a
    rw [remove_bias,act_pair,kick_raw,act_pair,map_sub,map_smul,smul_sub]
    abel

#print axioms XuGap.OriginalMeasure.Occupied.pair_remove
#print axioms XuGap.OriginalMeasure.Occupied.remove_bias
#print axioms XuGap.OriginalMeasure.Occupied.pair_shear

end XuGap.OriginalMeasure.Occupied
