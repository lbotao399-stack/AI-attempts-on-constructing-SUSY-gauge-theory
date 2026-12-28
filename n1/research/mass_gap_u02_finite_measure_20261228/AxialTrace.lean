import XuGap.AxialKernel
import XuGap.ProjectorTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Cancellation away from the actual massless kernel
-/

variable {I : Type} [Fintype I] [DecidableEq I] {H Q P : Matrix I I ℂ}

theorem ZeroProjection.fixed (p : ZeroProjection H P) (v : I → ℂ) (h : H *ᵥ v = 0) :
    P *ᵥ v = v := by
  obtain ⟨G,t,c⟩ := p.witness
  have e := congrArg (fun A : Matrix I I ℂ => A *ᵥ v) (t.trans c)
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,h,
    Matrix.mulVec_zero,sub_eq_zero] at e
  exact e.symm

theorem ZeroProjection.trace (p : ZeroProjection H P) :
    P.trace = (Module.finrank ℂ (LinearMap.ker H.mulVecLin):ℂ) := by
  rw [trace_projection _ p.idempotent]
  have h : LinearMap.range P.mulVecLin = LinearMap.ker H.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x,rfl⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,p.right,Matrix.zero_mulVec]
    · intro hv; exact ⟨v,p.fixed v hv⟩
  rw [h]

theorem ZeroProjection.axial_commute (p : ZeroProjection H P) (a : Axial H Q) :
    Commute P Q := by
  obtain ⟨G,t,c⟩ := p.witness
  have l : (1-P)*(Q*P) = 0 := by
    rw [t,c,mul_assoc,← mul_assoc H,a.anti,neg_mul,mul_assoc Q,p.right,
      mul_zero,neg_zero,mul_zero]
  have r : P*Q*(1-P) = 0 := by
    have eq : Q * H = -(H*Q) := by rw [a.anti,neg_neg]
    rw [t,← mul_assoc,mul_assoc P,eq,mul_neg,← mul_assoc,p.left,
      zero_mul,neg_zero,zero_mul]
  rw [sub_mul,one_mul,sub_eq_zero] at l
  rw [mul_sub,mul_one,sub_eq_zero] at r
  exact r.trans ((mul_assoc _ _ _).trans l.symm)

theorem ZeroProjection.trace_axial (p : ZeroProjection H P) (a : Axial H Q) :
    (Q*P).trace = Q.trace := by
  obtain ⟨G,t,c⟩ := p.witness
  have e : (Q * (H * G)).trace = -(Q * (H * G)).trace := by
    calc
      _ = (G * (Q * H)).trace := Matrix.trace_mul_cycle' _ _ _
      _ = -(Q * (H * G)).trace := by
        have eq : Q * H = -(H*Q) := by rw [a.anti,neg_neg]
        rw [eq,mul_neg,Matrix.trace_neg,← mul_assoc,Matrix.trace_mul_comm,c]
  have z : (Q * (H * G)).trace = 0 := by
    have w : (2:ℂ)*(Q*(H*G)).trace = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero,e.symm]
    exact (mul_eq_zero.mp w).resolve_left (by norm_num)
  rw [← t,mul_sub,mul_one,Matrix.trace_sub,sub_eq_zero] at z
  exact z.symm

#print axioms XuGap.OriginalMeasure.ZeroProjection.fixed
#print axioms XuGap.OriginalMeasure.ZeroProjection.trace
#print axioms XuGap.OriginalMeasure.ZeroProjection.axial_commute
#print axioms XuGap.OriginalMeasure.ZeroProjection.trace_axial

end XuGap.OriginalMeasure
