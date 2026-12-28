import XuGap.NativePeriodicTaylor947
import XuGap.NativeGridHessianEnergy947
namespace XuGap.NativeGridTaylorEnergy947
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridPeriodicLp947 XuGap.NativeGridShift947 XuGap.NativeGridMultiShift947
open XuGap.NativeGridMollifier947 XuGap.NativeGridMollifiedDerivative947 XuGap.NativeGridHessianEnergy947 XuGap.NativePeriodicTaylor947
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option linter.unusedSectionVars false

theorem smoothStep_periodic (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    ∀ i x,smoothStep n hn v ell he (shiftCoord i 1 x)=smoothStep n hn v ell he x := by
  intro i x
  unfold smoothStep
  congr 1
  funext w
  rw [shiftCoord_add_eq]
  rw [show x+(Pi.single i 1:Position)+w=shiftCoord i 1 (x+w) by rw [shiftCoord_add_eq]; abel]
  exact periodicStep_unit_period n hn v i (x+w)

theorem smoothStep_Hessian_uniform (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    ∃ C:ℝ,0≤C ∧ ∀ x,‖fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x‖≤C := by
  let k:=reflectedHessianNorm ell he
  let m:=∫ w,k w
  let B:=∑ j:Site n,‖v j‖
  have h0 (w:Position):0≤k w:=by unfold k reflectedHessianNorm; positivity
  have hm : 0 ≤ m :=integral_nonneg h0
  have hB : 0 ≤ B :=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨m*B,mul_nonneg hm hB,?_⟩
  intro x
  apply (smoothStep_Hessian_norm n hn v ell he x).trans
  change (∫ w,k w*‖periodicStep n hn v (x-w)‖) ≤ m*B
  unfold m
  rw [←integral_mul_const]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun w=>mul_nonneg (h0 w) (norm_nonneg _))
  · exact (reflectedHessianNorm_integrable ell he).mul_const B
  · exact Filter.Eventually.of_forall (fun w=>mul_le_mul_of_nonneg_left (periodicStep_bound n hn v _) (h0 w))

/-- Actual L² Taylor consistency for the mollified native row,
without a pointwise smoothness bound on the discontinuous step.
With h=n^-1 and ell=n^-1/4 this gives the required h ell^-2
smallness after rescaling the first-order operator. -/
theorem smoothStep_taylor_L2 (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) (a:Position) :
    let f:=smoothStep n hn v ell he
    (∫ x,‖f (x+a)-f x-fderiv ℝ f x a‖^2∂unitMeasure)≤
      ‖a‖^4*(ell⁻¹^2*(∫ w,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) w‖))^2*
        ∫ x,‖periodicStep n hn v x‖^2∂unitMeasure := by
  obtain ⟨C,hC,hb⟩:=smoothStep_Hessian_uniform n hn v ell he
  have ht:=periodic_taylor_L2 (smoothStep n hn v ell he) (smoothStep_contDiff n hn v ell he)
    (smoothStep_periodic n hn v ell he) C hC hb a
  refine ht.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (smoothStep_Hessian_L2 n hn v ell he) (by positivity)

end
end XuGap.NativeGridTaylorEnergy947
#print axioms XuGap.NativeGridTaylorEnergy947.smoothStep_periodic
#print axioms XuGap.NativeGridTaylorEnergy947.smoothStep_Hessian_uniform
#print axioms XuGap.NativeGridTaylorEnergy947.smoothStep_taylor_L2
