import ColorSites
import ReflectedPath
import XuGap.ActualNativeTorusWeight
import XuGap.ActualNativeSpinColorLift

/-!
# Reflected signed transport on the native torus
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.NativeFourierGradient947 (coordinateStep)

theorem turn_square (s : Step) : turnStep (turnStep s) = s := by
  rcases s with ⟨i,b⟩
  by_cases h : i=2 <;> simp [turnStep,opposite,h]

theorem turn_opposite (s : Step) : turnStep (opposite s) = opposite (turnStep s) := by
  by_cases h : s.1=2 <;> simp [turnStep,opposite,h]

omit [NeZero n] in
theorem shift_back (x : FlatSite n) (s : Step) :
    torusShift n (torusShift n x (stepVector s)) (stepVector (opposite s)) = x := by
  rw [torusShift_add,stepVector_opposite,torusShift_zero]

omit [NeZero n] in
theorem shift_ab (x : FlatSite n) (s t : Step) :
    torusShift n (torusShift n x (stepVector s)) (stepVector t) =
      torusShift n (torusShift n x (stepVector t)) (stepVector s) := by
  rw [torusShift_add,torusShift_add,add_comm]

theorem shift_forward (x : Site n) (i : Fin 4) :
    torusShift n (neutralSite n x) (stepVector (turnStep (i,true))) =
      neutralSite n (advance x i) := by
  rw [neutral_advance]
  funext j
  by_cases a : i=2 <;>
    simp [torusShift,turnStep,stepVector,opposite,coordinateStep,a,sub_eq_add_neg]
  split <;> simp

theorem shift_neighbor (x : Site n) (s : Step) :
    torusShift n (neutralSite n x) (stepVector (turnStep s)) =
      neutralSite n (neighbor x s) := by
  rcases s with ⟨i,_|_⟩
  · have e := shift_back (neutralSite n (retreat x i)) (turnStep (i,true))
    rw [shift_forward,back_forward,←turn_opposite] at e
    exact e
  · exact shift_forward x i

theorem carry_reverse (A : Config n) (x : Site n) (s : Step) :
    carry A (neighbor x s) (opposite s) = (carry A x s)⁻¹ := by
  rcases s with ⟨i,_|_⟩
  · simp [neighbor,opposite,carry]
  · have h : retreat (advance x i) i = x := by
      fin_cases i <;> simp [retreat,advance]
    simp [neighbor,opposite,carry,h]

def nativeU (A : Config n) (x : FlatSite n) (s : Step) :=
  adMatrix (carry A ((neutralSite n).symm x) (turnStep s))

def nativeStep (A : Config n) (x : FlatSite n) (s : Step) : Fiber →L[ℂ] Fiber :=
  colorLift (nativeU A x s)

theorem nativeStep_at (A : Config n) (x : Site n) (s : Step) :
    nativeStep A (neutralSite n x) (turnStep s) = colorLift (adMatrix (carry A x s)) := by
  simp only [nativeStep,nativeU,Equiv.symm_apply_apply,turn_square]

theorem nativeU_real (A : Config n) (x : FlatSite n) (s : Step) (i j : Fin 3) :
    star (nativeU A x s i j) = nativeU A x s i j := by
  simp [nativeU,adMatrix]

theorem native_cancel (A : Config n) (x : FlatSite n) (s : Step) :
    nativeStep A x s * nativeStep A (torusShift n x (stepVector s)) (opposite s) = 1 := by
  obtain ⟨y,rfl⟩ := (neutralSite n).surjective x
  obtain ⟨t,rfl⟩ := Function.Involutive.surjective turn_square s
  rw [shift_neighbor,←turn_opposite,nativeStep_at,nativeStep_at,carry_reverse,←colorLift_mul,
    ←adjoint_mul,mul_inv_cancel,adjoint_one,colorLift_one]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turn_square
#print axioms XuGap.MagneticGrid.turn_opposite
#print axioms XuGap.MagneticGrid.shift_back
#print axioms XuGap.MagneticGrid.shift_ab
#print axioms XuGap.MagneticGrid.shift_forward
#print axioms XuGap.MagneticGrid.shift_neighbor
#print axioms XuGap.MagneticGrid.carry_reverse
#print axioms XuGap.MagneticGrid.nativeStep_at
#print axioms XuGap.MagneticGrid.nativeU_real
#print axioms XuGap.MagneticGrid.native_cancel
