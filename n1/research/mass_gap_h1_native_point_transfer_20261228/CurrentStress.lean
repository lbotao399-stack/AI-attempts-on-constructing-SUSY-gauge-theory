import XuGap.HookStress

/-! Use the mixed component of the FZ current to define the symmetric
stress. The metric correction belongs to the physical representative. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

def currentPair (x y : SpinSlot) : V :=
  F.Q y.1 (F.bar y.2 (F.J x.1 x.2)) - F.deriv y.1 y.2 (F.J x.1 x.2)

def currentStress (κ : ℝ) : SpinStress V := fun x y =>
  (2 * Complex.I * (κ:ℂ))⁻¹ • (currentPair F x y + currentPair F y x)

def traceCorrection (U : SpinStress V) : V :=
  -(U (0,0) (1,1) - U (0,1) (1,0) - U (1,0) (0,1) + U (1,1) (0,0))

def fzStress (κ : ℝ) : SpinStress V := fun x y =>
  currentStress F κ x y + spinMetric x y • traceCorrection (currentStress F κ)

theorem fz_symmetric (κ : ℝ) (x y : SpinSlot) : fzStress F κ x y = fzStress F κ y x := by
  rw [fzStress,fzStress,currentStress,currentStress,add_comm (currentPair F x y)]
  rw [show spinMetric x y = spinMetric y x by
    rw [spinMetric,spinMetric,spinEps_swap x.1 y.1,spinEps_swap x.2 y.2,neg_mul_neg]]

theorem fz_identity {κ : ℝ} (hk : κ ≠ 0) :
    F.rightHook.StressIdentity (fzStress F κ) (Complex.I * κ) := by
  have h : (2 * Complex.I * (κ:ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hk)
  have pair (x y : SpinSlot) : (2*Complex.I*κ:ℂ) • fzStress F κ x y =
      currentPair F x y + currentPair F y x +
        (2*Complex.I*κ:ℂ) • spinMetric x y • traceCorrection (currentStress F κ) := by
    rw [fzStress, smul_add, currentStress, smul_inv_smul₀ h]
  intro b i z
  rw [← mul_assoc]
  have e : (2*Complex.I*κ:ℂ) • stressEval (fzStress F κ) i b z =
      spinEval z (fun j => spinEval z fun k => (2*Complex.I*κ:ℂ) • fzStress F κ (i,j) (b,k)) := by
    unfold stressEval spinEval
    module
  rw [e]
  simp only [HookFrame.pair,HookFrame.p,HookFrame.j,HookFrame.q,
    PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    pair,currentPair,map_smul,map_add,map_sub,spinMetric,spinEps,if_true,
    show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide,if_false]
  module

#print axioms XuGap.NativeSchwartz.currentPair
#print axioms XuGap.NativeSchwartz.currentStress
#print axioms XuGap.NativeSchwartz.traceCorrection
#print axioms XuGap.NativeSchwartz.fzStress
#print axioms XuGap.NativeSchwartz.fz_symmetric
#print axioms XuGap.NativeSchwartz.fz_identity
end XuGap.NativeSchwartz
