import D4Bridge.CurrentStress

/-! The opposite stress equation follows directly from the two mixed actions on the measured current. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

theorem reverse_pair (x y : SpinSlot) :
    currentPair F x.swap y.swap =
      F.deriv y.2 y.1 (F.J x.2 x.1) - F.bar y.1 (F.Q y.2 (F.J x.2 x.1)) := by
  simp only [currentPair,Prod.fst_swap,Prod.snd_swap]
  linear_combination (norm := module) F.mixed y.2 y.1 (F.J x.2 x.1)

theorem current_stress_pair {κ : ℝ} (hk : κ ≠ 0) :
    StressPair F (fzStress F κ) κ := by
  refine ⟨hk, fz_identity F hk, ?_⟩
  let T : SpinStress V := fun x y => fzStress F κ x.swap y.swap
  have h : (2 * Complex.I * (κ:ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hk)
  have pair (x y : SpinSlot) : (2 * -(Complex.I*κ):ℂ) • T x y =
      (F.bar y.1 (F.Q y.2 (F.J x.2 x.1)) - F.deriv y.2 y.1 (F.J x.2 x.1)) +
      (F.bar x.1 (F.Q x.2 (F.J y.2 y.1)) - F.deriv x.2 x.1 (F.J y.2 y.1)) +
      (2 * -(Complex.I*κ):ℂ) • spinMetric x y • traceCorrection (currentStress F κ) := by
    have e : spinMetric x.swap y.swap = spinMetric x y := mul_comm _ _
    unfold T fzStress
    rw [mul_neg,← mul_assoc,neg_smul,smul_add,currentStress,smul_inv_smul₀ h,
      reverse_pair,reverse_pair,e,neg_smul]
    abel
  intro b i z
  change _ = (2 * -(Complex.I*κ):ℂ) • stressEval T i b z + F.leftHook.p b z (F.leftHook.j i z) +
    F.leftHook.p i z (F.leftHook.j b z)
  have e : (2 * -(Complex.I*κ):ℂ) • stressEval T i b z =
      spinEval z (fun j => spinEval z fun k => (2 * -(Complex.I*κ):ℂ) • T (i,j) (b,k)) := by
    unfold stressEval spinEval
    module
  rw [e]
  simp only [HookFrame.pair,HookFrame.p,HookFrame.j,HookFrame.q,
    PointMultiplet.leftHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    pair,map_smul,map_add,map_sub,spinMetric,spinEps,if_true,
    show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide,if_false]
  module

#print axioms XuGap.NativeSchwartz.reverse_pair
#print axioms XuGap.NativeSchwartz.current_stress_pair
end XuGap.NativeSchwartz
