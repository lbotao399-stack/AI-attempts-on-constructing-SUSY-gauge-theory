import XuGap.WardExterior
import XuGap.WardMotionFrame

/-!
# Bilinear actions of the original creation and charge-contraction rows
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

theorem frame_linear (n : ℕ) : (physicalFrame n).Linear where
  C_add u v := by
    apply LinearMap.ext
    intro a
    change gen (u+v) * a = gen u * a + gen v * a
    simp only [gen,map_add,add_mul]
  C_scale c v := by
    apply LinearMap.ext
    intro a
    change gen (c • v) * a = c • (gen v * a)
    simp only [gen,map_smul,smul_mul_assoc]
  A_add u v := by
    apply LinearMap.ext
    intro a
    change leftErase ((u+v) ᵥ* charge) a =
      leftErase (u ᵥ* charge) a + leftErase (v ᵥ* charge) a
    simp only [Matrix.add_vecMul,leftErase,LinearMap.comp_apply,map_add,LinearMap.add_apply]
  A_scale c v := by
    apply LinearMap.ext
    intro a
    change leftErase ((c • v) ᵥ* charge) a = c • leftErase (v ᵥ* charge) a
    simp only [Matrix.vecMul_smul,leftErase,LinearMap.comp_apply,map_smul,LinearMap.smul_apply]

def front_test {n : ℕ} (a : Bra (Slot n)) : Test (Slot n) →ₗ[ℂ] Bra (Slot n) where
  toFun := fun u => (physicalFrame n).C u a
  map_add' u v := by rw [(frame_linear n).C_add,LinearMap.add_apply]
  map_smul' c v := by rw [(frame_linear n).C_scale,LinearMap.smul_apply]; rfl

#print axioms XuGap.Measured.frame_linear
#print axioms XuGap.Measured.front_test

end XuGap.Measured
