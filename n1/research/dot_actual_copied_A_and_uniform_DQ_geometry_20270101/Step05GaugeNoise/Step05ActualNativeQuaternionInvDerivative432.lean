import Step05ActualNativeQuaternionDerivative432

namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped ContDiff
noncomputable section

theorem actualOldQuaternionReadDerivativeInv432(f:ℝ→SU2)(hf0:f 0=1)
    (hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0):
    deriv (fun s=>actualOldQuaternionRead432 ((f s)⁻¹)) 0=
      -deriv (fun s=>actualOldQuaternionRead432 (f s)) 0:=by
  have h:=actualOldQuaternionReadDerivativeProd432 f (fun s=>(f s)⁻¹) hf0 (by simp [hf0]) hf
    (rawTopGroupInverseEntrySmoothAt432 0 f hf)
  simp only [mul_inv_cancel,deriv_const] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldQuaternionReadDerivativeInv432
