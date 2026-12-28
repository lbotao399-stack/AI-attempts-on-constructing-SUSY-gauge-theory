import XuGap.ActualBoostedCropInput
import XuGap.PhysicalBand
import XuGap.RestSpace
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
theorem actualLongitudinalBoost_space (t:ℝ) (p:FourMomentum):
    (rapidityMap actualLongitudinalAxis t p).2=boostSpace t (jointVector p):=by
  ext i
  fin_cases i
  · exact (actualLongitudinalBoost_transverse t p).1
  · exact (actualLongitudinalBoost_transverse t p).2
  · unfold rapidityMap actualLongitudinalAxis boostSpace
    have h:⟪p.2,EuclideanSpace.single (2:Fin 3) (1:ℝ)⟫_ℝ=p.2 2:=by
      rw [real_inner_comm,EuclideanSpace.inner_single_left];simp
    simp only [h,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,Pi.single_apply,if_pos rfl]
    change p.2 2+(((p.1+p.2 2)/t-t*(p.1-p.2 2))/2-p.2 2)*1=_
    change _=((p.1+p.2 2)/t-t*(p.1-p.2 2))/2
    ring
theorem actualBoostSpace_sub (t:ℝ) (k l:Momentum):
    boostSpace t (k-l)=boostSpace t k-boostSpace t l:=by
  ext i;fin_cases i
  · rfl
  · rfl
  · change (((k-l) 0+(k-l) 3)/t-t*((k-l) 0-(k-l) 3))/2=
      ((k 0+k 3)/t-t*(k 0-k 3))/2-((l 0+l 3)/t-t*(l 0-l 3))/2
    simp only [PiLp.sub_apply]
    ring
theorem actualSpatialPhase_sub (p q y:Spatial):
    spatialPhase (p-q) y=spatialPhase p y*spatialPhase q (-y):=by
  simp only [spatialPhase,inner_sub_right,inner_neg_left,Complex.ofReal_sub,Complex.ofReal_neg,
    sub_eq_add_neg,inner_add_right,inner_neg_right,Complex.ofReal_add,add_mul,Complex.exp_add]
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} [Group L] [TopologicalSpace L] (A:LorentzAction S L)
theorem actualBoostSpatial_phase (t:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t)
    (p:FourMomentum) (y:Spatial):
    offsetPhase (jointVector p) ((A.position a).symm (spaceVector y))=
      spatialPhase (boostSpace t (jointVector p)) y:=by
  have h:=scaled_phase 1 p ((A.position a).symm (spaceVector y))
  simp only [one_smul] at h
  rw [h,←A.dual a ((A.position a).symm (spaceVector y)) p,
    LinearEquiv.apply_symm_apply,ha]
  have h1:offsetPhase (jointVector (rapidityMap actualLongitudinalAxis t p)) (spaceVector y)
      =translationWave (splitPosition (spaceVector y)) (rapidityMap actualLongitudinalAxis t p):=by
    simpa only [one_smul] using scaled_phase 1 (rapidityMap actualLongitudinalAxis t p) (spaceVector y)
  rw [←h1]
  have h2:=spaceVector_phase (jointVector (rapidityMap actualLongitudinalAxis t p)) 0 y
  simp only [offsetPhase,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,zero_add] at h2
  change spatialPhase (boostSpace 1 (jointVector (rapidityMap actualLongitudinalAxis t p))) y=_ at h2
  have h3:boostSpace 1 (jointVector (rapidityMap actualLongitudinalAxis t p))=
      (rapidityMap actualLongitudinalAxis t p).2:=by
    ext j;fin_cases j
    · rfl
    · rfl
    · change (((rapidityMap actualLongitudinalAxis t p).1+(rapidityMap actualLongitudinalAxis t p).2 2)/1-
        1*((rapidityMap actualLongitudinalAxis t p).1-(rapidityMap actualLongitudinalAxis t p).2 2))/2=_
      ring_nf
      rfl
  rw [h3,actualLongitudinalBoost_space] at h2
  exact h2.symm
#print axioms XuGap.actualLongitudinalBoost_space
#print axioms XuGap.actualBoostSpace_sub
#print axioms XuGap.actualSpatialPhase_sub
#print axioms XuGap.actualBoostSpatial_phase
end XuGap
