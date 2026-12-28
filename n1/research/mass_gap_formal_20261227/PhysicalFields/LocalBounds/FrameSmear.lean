import LocalBounds.FrameRotate
import LocalBounds.FrameSite

/-!
# The same odd tensor in the FZ descent and both low-energy endpoints

The contraction of the dotted curl is smeared only after rotating
the point fields. The recovered primitive is the even component of the
rotated B-star. The normalization cancels exactly once.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)
    {z p : Z}
local notation "EndD" => Module.End ℂ D

theorem Compose.smear_bar (f : τ) (z : Z) (X : V) :
    M.smear f true (D1.barz M z X) = spinVariation S z false (M.smear f false X) := by
  simp only [D1.barz,D1.mix,spinVariation,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,M.hbar,Bool.not_true]

theorem Compose.smear_curl (f : τ) (z : Z) :
    specialCurl (M.fz f) z = (M.fz f).c₁ • M.smear f true (D1.curl M z) := by
  simp only [specialCurl,rowField,spinDerivative,spinVariation,spinCurrent,D1.curl,D1.pz,
    D1.barz,D1.jz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    map_sub,M.hd,M.hbar,M.hJ,Bool.not_true,Bool.false_eq_true,if_false]
  module

theorem Compose.special_primitive {R : SU2 →* (V ≃ₗ[ℂ] V)} (h : pointRotations M R)
    (hz : det z (perp z) = 1) (f : τ) :
    specialCurl (M.fz f) z =
      spinVariation S (perp z) false (M.smear f false (R (spinTurn z hz) M.Bstar)) := by
  have fac : (M.fz f).c₁ * (-2 * M.cX) = 1 := by
    rw [← M.common f,mul_left_comm,FZ.scalar_factor]
    norm_num
  rw [smear_curl,turn_curl M h hz,map_smul,map_smul,smul_smul,fac,one_smul,smear_bar]

def Compose.pointFrame (R : SU2 →* (V ≃ₗ[ℂ] V)) (hz : det z (perp z) = 1)
    (f : τ) (w : Spacetime) :=
  frameFields (M.fz f) z (perp z) (M.smear f false (R (spinTurn z hz) M.Bstar)) w

theorem Compose.point_frame {R : SU2 →* (V ≃ₗ[ℂ] V)} (h : pointRotations M R)
    (hz : det z (perp z) = 1) (f : τ) (w : Spacetime) :
    siteRelations (spinCharge S (perp z)) (vectorGenerator S (direction z))
      (vectorGenerator S w) (pointFrame M R hz f w) :=
  frame_site (M.fz f) hz _ (special_primitive M h hz f) w

theorem Compose.null_tested (f : τ) (z : Z) :
    D1.tested M f (diag (odd M) z) = nullField (M.fz f) z := by
  simp [D1.tested,diag,odd,bar,lin,M.hbar,M.hJ,nullField,rowField,spinCurrent,
    spinVariation,FZ.c₁,M.common,map_add,map_smul]
  module

#print axioms XuGap.Compose.smear_bar
#print axioms XuGap.Compose.smear_curl
#print axioms XuGap.Compose.special_primitive
#print axioms XuGap.Compose.point_frame
#print axioms XuGap.Compose.null_tested
end XuGap
