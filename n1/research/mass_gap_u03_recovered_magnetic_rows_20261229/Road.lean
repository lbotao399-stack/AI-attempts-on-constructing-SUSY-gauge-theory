import Recovered.Fibre
import NativeLink
import BasedLoop

/-! Both end factors are literal adjoint products of the seamed links. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
open XuGap.ActualNativeBandHaar
structure Road (n : ℕ) where
  base : Site n
  steps : List Step

def Road.op (p : Road n) (A : Config n) : COp :=
  colorLift (adMatrix (pathProduct A p.steps p.base))

theorem road_unit (p : Road n) (A : Config n) : ‖p.op A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro u
  rw [Road.op,color_is_link,LinearIsometry.norm_map,one_mul]

theorem lifted_entry (g : SU2) (i j : CIndex) :
    colorEntry (colorLift (adMatrix g)) i j =
      if i.2 = j.2 then adMatrix g i.1 j.1 else 0 := by
  rw [colorEntry,colorBasis_inner,colorLift_apply,Finset.sum_eq_single j.1]
  · rw [colorBasis_apply,if_pos rfl,PiLp.smul_apply]
    by_cases h : i.2 = j.2
    · simp [basisSpin,EuclideanSpace.single_apply,h]
    · simp [basisSpin,EuclideanSpace.single_apply,h,Ne.symm h]
  · intro t _ h
    rw [colorBasis_apply,if_neg h,smul_zero]
  · simp

#print axioms XuGap.MagneticGrid.Recovered.Road
#print axioms XuGap.MagneticGrid.Recovered.Road.op
#print axioms XuGap.MagneticGrid.Recovered.road_unit
#print axioms XuGap.MagneticGrid.Recovered.lifted_entry

end XuGap.MagneticGrid.Recovered
end
