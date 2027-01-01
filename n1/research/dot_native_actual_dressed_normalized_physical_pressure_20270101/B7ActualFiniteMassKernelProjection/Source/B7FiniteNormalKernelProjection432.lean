import B7ActualOldOriginalAPMasslessContactZero432
import Mathlib.LinearAlgebra.Projection

/-! A true normal finite operator has complementary kernel and range,
and the unique projection on its kernel along its range gives an
invertible zero-mode completion. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix ComplexOrder
variable {n:ℕ}[NeZero n]

theorem normal_kernel_range_compl (D:Op n)(hn:star D*D=D*star D):
    IsCompl (LinearMap.ker D.mulVecLin) (LinearMap.range D.mulVecLin):=by
  apply (Submodule.isCompl_iff_disjoint _ _ (by
    have h:=LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    omega)).mpr
  rw [Submodule.disjoint_def]
  intro v hv hr
  obtain ⟨u,hu⟩:=hr
  change D*ᵥv=0 at hv
  change D*ᵥu=v at hu
  have h0:(D*star D)*ᵥv=0:=by rw [←hn,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  have hs:star D*ᵥv=0:=(Matrix.self_mul_conjTranspose_mulVec_eq_zero D v).mp h0
  have hu0:(star D*D)*ᵥu=0:=by rw [←Matrix.mulVec_mulVec,hu,hs]
  have hd:D*ᵥu=0:=(Matrix.conjTranspose_mul_self_mulVec_eq_zero D u).mp hu0
  exact hu.symm.trans hd

theorem normal_kernel_projection_exists (D:Op n)(hn:star D*D=D*star D):
    ∃P:Op n,P*P=P ∧ D*P=0 ∧ P*D=0 ∧ IsUnit (D+P) ∧
      LinearMap.range P.mulVecLin=LinearMap.ker D.mulVecLin:=by
  let K:=LinearMap.ker D.mulVecLin
  let R:=LinearMap.range D.mulVecLin
  let h:=normal_kernel_range_compl D hn
  let p:=K.projection R h
  let P:Op n:=LinearMap.toMatrix' p
  have hpv (v:Slot n→ℂ):P*ᵥv=p v:=LinearMap.toMatrix'_mulVec p v
  have hpm (v:Slot n→ℂ):p v∈K:=by
    have hr:LinearMap.range p=K:=Submodule.range_projection h
    rw [←hr]
    exact LinearMap.mem_range_self p v
  have hP:P*P=P:=by
    apply Matrix.ext_iff_mulVec.mpr;intro v
    rw [←Matrix.mulVec_mulVec,hpv,hpv,Submodule.projection_apply_of_mem_left h (hpm v)]
  have hDP:D*P=0:=by
    apply Matrix.ext_iff_mulVec.mpr;intro v
    rw [←Matrix.mulVec_mulVec,hpv,Matrix.zero_mulVec]
    exact hpm v
  have hPD:P*D=0:=by
    apply Matrix.ext_iff_mulVec.mpr;intro v
    rw [←Matrix.mulVec_mulVec,hpv,Matrix.zero_mulVec]
    exact Submodule.projection_apply_of_mem_right h (LinearMap.mem_range_self D.mulVecLin v)
  refine ⟨P,hP,hDP,hPD,?_,?_⟩
  · apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    let w:=u-v
    have hw:(D+P)*ᵥw=0:=by simp [w,Matrix.mulVec_sub,huv]
    have hPw:P*ᵥw=0:=by
      have ht:=congrArg (P*ᵥ·) hw
      rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,mul_add,hP,hPD,zero_add] at ht
      exact ht
    have hDw:D*ᵥw=0:=by
      rw [Matrix.add_mulVec,hPw,add_zero] at hw
      exact hw
    have hww:P*ᵥw=w:=by
      rw [hpv]
      exact Submodule.projection_apply_of_mem_left h hDw
    exact sub_eq_zero.mp (hww.symm.trans hPw)
  · have he:P.mulVecLin=p:=LinearMap.ext hpv
    rw [he,Submodule.range_projection h]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.normal_kernel_projection_exists
