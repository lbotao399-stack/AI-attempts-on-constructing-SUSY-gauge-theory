import XuGap.ActualSpatialAxisRotation
import XuGap.MomentumSymbols
import XuGap.ContinuumSector
noncomputable section
open scoped InnerProductSpace
namespace XuGap
theorem actualTimePhase_injective {a b:ℝ} (h:timePhase a=timePhase b):a=b:=by
  have hd (z:ℝ):HasDerivAt (timePhase z) ((z:ℂ)*Complex.I) 0:=by
    have h:=(((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const (z:ℂ)).mul_const Complex.I).cexp
    unfold timePhase
    simpa using h
  have hh:=hd a
  rw [h] at hh
  have he:=hh.unique (hd b)
  have hz:(a:ℂ)=(b:ℂ):=mul_right_cancel₀ Complex.I_ne_zero he
  exact_mod_cast hz
theorem actualTranslationWave_injective {x y:Momentum}
    (h:∀ p:FourMomentum,translationWave (splitPosition x) p=translationWave (splitPosition y) p):x=y:=by
  let z:=x-y
  have hp:timePhase ⟪z,x⟫_ℝ=timePhase ⟪z,y⟫_ℝ:=by
    funext t
    have he (w:Momentum):translationWave (splitPosition w) (splitPosition (t • z))=timePhase ⟪z,w⟫_ℝ t:=by
      have hh:=scaled_phase 1 (splitPosition (t • z)) w
      simp only [one_smul] at hh
      rw [←hh,actualJointVector_split,offsetPhase,timePhase,real_inner_smul_right,real_inner_comm w z]
    simpa only [he] using h (splitPosition (t • z))
  have hh:=actualTimePhase_injective hp
  have he:⟪z,z⟫_ℝ=0:=by
    change ⟪z,x-y⟫_ℝ=0
    rw [inner_sub_right,hh,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} [Group L] [TopologicalSpace L] (A:LorentzAction S L)
theorem actualLorentz_position_fixed_of_phase (a:L) (x:Momentum)
    (h:∀ p:FourMomentum,translationWave (splitPosition x) (A.momentum a p)=translationWave (splitPosition x) p):
    A.position a x=x:=by
  apply actualTranslationWave_injective
  intro p
  let q:=A.momentum a⁻¹ p
  have hq:A.momentum a q=p:=by
    unfold q
    rw [←A.productMomentum,mul_inv_cancel,A.unitMomentum]
  calc
    _=translationWave (splitPosition (A.position a x)) (A.momentum a q):=by rw [hq]
    _=translationWave (splitPosition x) q:=A.dual a x q
    _=translationWave (splitPosition x) (A.momentum a q):=(h q).symm
    _=_:=by rw [hq]
theorem actualLorentz_transverse_fixed (a:L) (n:Spatial) (t:ℝ) (x:Momentum)
    (h:A.momentum a=rapidityMap n t) (h0:(splitPosition x).1=0)
    (hperp:⟪(splitPosition x).2,n⟫_ℝ=0):A.position a x=x:=by
  apply actualLorentz_position_fixed_of_phase A a x
  intro p
  rw [h,rapidityMap_wave]
  have hx:rapidityMap n t (splitPosition x)=splitPosition x:=by
    unfold rapidityMap
    apply Prod.ext <;> simp [h0,hperp]
  rw [hx]
#print axioms XuGap.actualTimePhase_injective
#print axioms XuGap.actualTranslationWave_injective
#print axioms XuGap.actualLorentz_position_fixed_of_phase
#print axioms XuGap.actualLorentz_transverse_fixed
end XuGap
