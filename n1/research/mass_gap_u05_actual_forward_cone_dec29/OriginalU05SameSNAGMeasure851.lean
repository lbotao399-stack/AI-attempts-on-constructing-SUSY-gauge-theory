import XuGap.TranslationWaves
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.LinearMap
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory BoundedContinuousFunction Real
open scoped InnerProductSpace
def originalMomentumBilinear851 : FourMomentum→ₗ[ℝ]FourMomentum→ₗ[ℝ]ℝ where
  toFun p:={
    toFun q:=p.1*q.1+⟪p.2,q.2⟫_ℝ
    map_add' x y:=by simp [inner_add_right]; ring
    map_smul' c x:=by simp [inner_smul_right]; ring
  }
  map_add' x y:=by apply LinearMap.ext; intro q; simp [inner_add_left]; ring
  map_smul' c x:=by
    apply LinearMap.ext; intro q
    change (c*x.1)*q.1+⟪c • x.2,q.2⟫_ℝ=c*(x.1*q.1+⟪x.2,q.2⟫_ℝ)
    rw [real_inner_smul_left]
    ring

theorem originalMomentumBilinear_apply851 (p q:FourMomentum):
    originalMomentumBilinear851 p q=p.1*q.1+⟪p.2,q.2⟫_ℝ:=rfl

theorem originalMomentumBilinear_cont851:
    Continuous (fun z:FourMomentum×FourMomentum=>originalMomentumBilinear851 z.1 z.2) := by
  simp only [originalMomentumBilinear_apply851]
  fun_prop

theorem originalMomentumBilinear_nondegenerate851 (p:FourMomentum) (hp:p≠0):
    originalMomentumBilinear851 p≠0 := by
  intro hz
  have h:=congrArg (fun A:FourMomentum→ₗ[ℝ]ℝ=>A p) hz
  change p.1*p.1+⟪p.2,p.2⟫_ℝ=0 at h
  rw [real_inner_self_eq_norm_sq] at h
  have h1:p.1=0:=by nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
  have h2:‖p.2‖=0:=by nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
  exact hp (Prod.ext h1 (norm_eq_zero.mp h2))

theorem originalMomentumCharCoincides851 (u p:FourMomentum):
    char continuous_probChar originalMomentumBilinear_cont851 u p=translationWave u p := by
  rw [char_apply,probChar_apply,originalMomentumBilinear_apply851,translationWave,timePhase]
  rw [real_inner_comm,mul_comm p.1 u.1]
  simp

variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 (S:JointSpectrum H) (T:JointSpectrum K) (J:H≃ₗᵢ[ℂ]K)
 (hU:∀ x v,J (S.U x v)=T.U x (J v))

include hU in
theorem originalU05SameSNAGMeasure851 (v:H):S.μ v=T.μ (J v) := by
  letI:=S.finite v
  letI:=T.finite (J v)
  refine ext_of_integral_char_eq continuous_probChar probChar_ne_one
    originalMomentumBilinear_nondegenerate851 originalMomentumBilinear_cont851 ?_
  intro x
  simp_rw [originalMomentumCharCoincides851]
  rw [←S.measure (translationWave_bounded x),←T.measure (translationWave_bounded x)]
  change ⟪v,S.U x v⟫_ℂ=⟪J v,T.U x (J v)⟫_ℂ
  rw [←hU,J.inner_map_map]

include hU in
theorem originalU05SameSNAGRead851 (f:FourMomentum→ℂ) (hf:BoundedSymbol f) (v:H):
    J (S.read f v)=T.read f (J v) := by
  let A: H→ₗ[ℂ]H := (S.read f).toLinearMap-
    J.symm.toLinearEquiv.toLinearMap.comp ((T.read f).toLinearMap.comp J.toLinearEquiv.toLinearMap)
  have hDiag (w:H):⟪A w,w⟫_ℂ=0 := by
    have hh:=S.measure hf w
    rw [originalU05SameSNAGMeasure851 S T J hU w,←T.measure hf (J w)] at hh
    have hz:⟪w,S.read f w⟫_ℂ=⟪w,J.symm (T.read f (J w))⟫_ℂ:=by
      rw [hh,←J.inner_map_map w (J.symm (T.read f (J w))),J.apply_symm_apply]
    unfold A
    simp only [LinearMap.sub_apply,ContinuousLinearMap.coe_coe,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,inner_sub_left]
    rw [←inner_conj_symm (S.read f w),←inner_conj_symm (J.symm (T.read f (J w))),hz,sub_self]
  have he: A=0 := (inner_map_self_eq_zero A).mp hDiag
  have hEq := congrArg (fun L:H→ₗ[ℂ]H=>L v) he
  change S.read f v-J.symm (T.read f (J v))=0 at hEq
  rw [sub_eq_zero] at hEq
  rw [hEq,J.apply_symm_apply]

#print axioms originalMomentumBilinear_nondegenerate851
#print axioms originalMomentumCharCoincides851
#print axioms originalU05SameSNAGMeasure851
#print axioms originalU05SameSNAGRead851
end
end XuGap.NativeSchwartz
