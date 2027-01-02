import ActualPortTargetHeatThermalAffine432
import ActualPortTargetCutCharge432
/-! Exact actual target affine PRE kernel and time convention.  The
literal physical cut, spinJ and target charge recover the target heat
operator, not a separately chosen chiral basis. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetPackedKernel432(U:Bkg (More N))(d:Site N)(u:ℝ):
    let V:=actualPortNativeGaugeField432 U
    let H:=actualPortTargetFineH432 d V
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    let B:=@cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b)
      (actualPortTargetLowerCut432 N)ᶜ
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    J*(B-(1-B))=C ∧
    C*(1-B)+J*((1/2:ℝ) • ((1:Op (Tx N (Fin 3)))+cfc (fun x:ℝ=>Real.tanh ((u/2)*x)) H))=
      C*actualPortTargetAuxHeatOperator432 d u 0 V:=by
  intro V H J B C
  obtain ⟨hC,hBase⟩:=actualPortTargetCutCharge432 N
  refine ⟨hC,?_⟩
  have hTime:(fun x:ℝ=>Real.tanh ((u/2)*x))=(fun x:ℝ=>Real.tanh (u*x/2)):=by
    funext x;congr 1;ring
  rw [hBase,hTime]
  exact (actualPortTargetHeatThermalAffine432 U d u).symm
theorem actualPortTargetPackedWeightTime432(U:Bkg (More N))(d:Site N)(u:ℝ):
    Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh ((u/2)*x)))
      (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)))).re/2)=
      actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 U):=by
  have hTime:(fun x:ℝ=>Real.log (Real.cosh ((u/2)*x)))=
      (fun x:ℝ=>Real.log (Real.cosh (u*x/2))):=by funext x;congr 2;ring
  rw [hTime] <;> rfl
end
end Paper
#print axioms Paper.actualPortTargetPackedKernel432
#print axioms Paper.actualPortTargetPackedWeightTime432
