import XuGap.ActualSeminormRegular
import XuGap.ActualPairCenterSplit
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
def ActualUniformSeminormRegular {α:Type*} (D:α→Module.End ℂ S.resolution.smooth):Prop:=
  ∀ m:ℕ,∃ n:ℕ,∃ C:ℝ,0≤C∧∀ d:α,∀ v:S.resolution.smooth,
    S.resolution.pieces.p m (D d v)≤C*S.resolution.pieces.p n v
variable {α:Type*}
theorem ActualUniformSeminormRegular.constant (D:Module.End ℂ S.resolution.smooth)
    (hD:ActualSeminormRegular S D):ActualUniformSeminormRegular S (fun _:α=>D):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  exact ⟨n,C,hC,fun _=>h⟩
theorem ActualUniformSeminormRegular.add {D F:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (hF:ActualUniformSeminormRegular S F):
    ActualUniformSeminormRegular S (fun a=>D a+F a):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  obtain ⟨k,K,hK,h'⟩:=hF m
  refine ⟨max n k,C+K,by positivity,fun d v=>?_⟩
  rw [LinearMap.add_apply,add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add ((h d v).trans
    (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_left _ _) v) hC)) ((h' d v).trans
      (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_right _ _) v) hK)))
theorem ActualUniformSeminormRegular.smul {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (c:ℂ):
    ActualUniformSeminormRegular S (fun a=>c • D a):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  refine ⟨n,‖c‖*C,by positivity,fun d v=>?_⟩
  rw [LinearMap.smul_apply,map_smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h d v) (norm_nonneg _)
theorem ActualUniformSeminormRegular.sub {D F:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (hF:ActualUniformSeminormRegular S F):
    ActualUniformSeminormRegular S (fun a=>D a-F a):=by
  have h:=ActualUniformSeminormRegular.add S hD (ActualUniformSeminormRegular.smul S hF (-1:ℂ))
  convert h using 1
  funext a
  rw [sub_eq_add_neg]
  exact congrArg (fun z:Module.End ℂ S.resolution.smooth=>D a+z) (neg_one_smul ℂ (F a)).symm
theorem ActualUniformSeminormRegular.mul {D F:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (hF:ActualUniformSeminormRegular S F):
    ActualUniformSeminormRegular S (fun a=>D a*F a):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  obtain ⟨k,K,hK,h'⟩:=hF n
  refine ⟨k,C*K,by positivity,fun d v=>?_⟩
  rw [Module.End.mul_apply,mul_assoc]
  exact (h d (F d v)).trans (mul_le_mul_of_nonneg_left (h' d v) hC)
theorem ActualUniformSeminormRegular.shift {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (x:α→Momentum):
    ActualUniformSeminormRegular S (fun d=>S.shiftCore (x d) (D d)):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  refine ⟨n,C,hC,fun d v=>?_⟩
  change S.resolution.pieces.p m (S.translate (x d) (D d (S.translate (-(x d)) v)))≤_
  rw [actualTranslate_p_eq]
  simpa only [actualTranslate_p_eq] using h d (S.translate (-(x d)) v)
theorem ActualUniformSeminormRegular.each {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D) (d:α):ActualSeminormRegular S (D d):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  exact ⟨n,C,hC,h d⟩
theorem ActualUniformSeminormRegular.norm {D:α→Module.End ℂ S.resolution.smooth}
    (hD:ActualUniformSeminormRegular S D):
    ∃ n:ℕ,∃ C:ℝ,0≤C∧∀ d:α,∀ v:S.resolution.smooth,‖D d v‖≤C*S.resolution.pieces.p n v:=by
  obtain ⟨n,C,hC,h⟩:=hD 2
  exact ⟨n,2*C,by positivity,fun d v=>(S.resolution.norm_bound _).trans
    ((mul_le_mul_of_nonneg_left (h d v) (by norm_num)).trans_eq (by ring))⟩
#print axioms XuGap.ActualUniformSeminormRegular.constant
#print axioms XuGap.ActualUniformSeminormRegular.add
#print axioms XuGap.ActualUniformSeminormRegular.smul
#print axioms XuGap.ActualUniformSeminormRegular.sub
#print axioms XuGap.ActualUniformSeminormRegular.mul
#print axioms XuGap.ActualUniformSeminormRegular.shift
#print axioms XuGap.ActualUniformSeminormRegular.each
#print axioms XuGap.ActualUniformSeminormRegular.norm
end XuGap
