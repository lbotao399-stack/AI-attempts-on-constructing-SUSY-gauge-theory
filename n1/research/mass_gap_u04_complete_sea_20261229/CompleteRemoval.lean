import XuGap.PackedContractions
import XuGap.CoordinateLine

/-!
# Contraction through one complete coordinate pair
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {I : Type} [Fintype I] (C : Matrix I I ℂ)
    (u v z : Test I) (a : Bra I)

theorem remove_two :
    remove z (centered C v (centered C u a)) =
      centered C v (centered C u (remove z a)) - centered C (kick u v z) a := by
  rw [remove_centered,remove_centered,map_sub,map_smul,kick,map_sub,map_smul,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    dotProduct_comm u z,dotProduct_comm v z]
  abel

theorem kick_centered (hc : Cᵀ = -C) :
    centered C (kick u v z) (centered C v (centered C u a)) = 0 := by
  rw [kick,map_sub,map_smul,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,centered_repeat hc,centered_anti hc u v,
    centered_repeat hc,map_zero,neg_zero,smul_zero,smul_zero,sub_zero]

variable {n : ℕ} (i j : Slot n) (h : unitRow i ᵥ* charge = unitRow j)
    (t : ℂ) (f : Test (Slot n)) (b : Bra (Slot n))
include h

theorem remove_put :
    remove f ((coordinate i).put b) = (coordinate i).put (remove f b) -
      centered charge (kick (unitRow i) (unitRow j) f) b := by
  rw [coordinate_put,coordinate_put,h,remove_two]

theorem kick_put :
    centered charge (kick (unitRow i) (unitRow j) f) (b + t • (coordinate i).put b) =
      centered charge (kick (unitRow i) (unitRow j) f) b := by
  rw [map_add,map_smul,coordinate_put,h,kick_centered _ _ _ _ _ charge_transpose,
    smul_zero,add_zero]

#print axioms XuGap.OriginalMeasure.Occupied.Mass.remove_two
#print axioms XuGap.OriginalMeasure.Occupied.Mass.kick_centered
#print axioms XuGap.OriginalMeasure.Occupied.Mass.remove_put
#print axioms XuGap.OriginalMeasure.Occupied.Mass.kick_put

end XuGap.OriginalMeasure.Occupied.Mass
