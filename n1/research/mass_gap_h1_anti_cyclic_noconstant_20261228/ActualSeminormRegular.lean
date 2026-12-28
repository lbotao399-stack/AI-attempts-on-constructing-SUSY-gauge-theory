import XuGap.ActualTranslateSeminorm
import XuGap.ActualPairShift
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
def ActualSeminormRegular (D:Module.End ℂ S.resolution.smooth):Prop:=
  ∀ m:ℕ,∃ n:ℕ,∃ C:ℝ,0≤C∧∀ v:S.resolution.smooth,
    S.resolution.pieces.p m (D v)≤C*S.resolution.pieces.p n v
theorem ActualSeminormRegular.one:ActualSeminormRegular S 1:=by
  intro m
  exact ⟨m,1,zero_le_one,fun _=>by simp⟩
theorem ActualSeminormRegular.add {D F:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D) (hF:ActualSeminormRegular S F):ActualSeminormRegular S (D+F):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  obtain ⟨k,K,hK,h'⟩:=hF m
  refine ⟨max n k,C+K,by positivity,fun v=>?_⟩
  rw [LinearMap.add_apply,add_mul]
  refine (map_add_le_add _ _ _).trans (add_le_add ((h v).trans ?_) ((h' v).trans ?_))
  · exact mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_left _ _) v) hC
  · exact mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_right _ _) v) hK
theorem ActualSeminormRegular.smul {D:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D) (c:ℂ):ActualSeminormRegular S (c • D):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  refine ⟨n,‖c‖*C,by positivity,fun v=>?_⟩
  rw [LinearMap.smul_apply,map_smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
theorem ActualSeminormRegular.mul {D F:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D) (hF:ActualSeminormRegular S F):ActualSeminormRegular S (D*F):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  obtain ⟨k,K,hK,h'⟩:=hF n
  refine ⟨k,C*K,by positivity,fun v=>?_⟩
  rw [Module.End.mul_apply,mul_assoc]
  exact (h (F v)).trans (mul_le_mul_of_nonneg_left (h' v) hC)
theorem ActualSeminormRegular.shift {D:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D) (x:Momentum):ActualSeminormRegular S (S.shiftCore x D):=by
  intro m
  obtain ⟨n,C,hC,h⟩:=hD m
  refine ⟨n,C,hC,fun v=>?_⟩
  change S.resolution.pieces.p m (S.translate x (D (S.translate (-x) v)))≤_
  rw [actualTranslate_p_eq]
  simpa only [actualTranslate_p_eq] using h (S.translate (-x) v)
theorem ActualSeminormRegular.shift_bound {D:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D):
    ∃ n:ℕ,∃ C:ℝ,0≤C∧∀ x:Momentum,∀ v:S.resolution.smooth,
      ‖S.shiftCore x D v‖≤C*S.resolution.pieces.p n v:=by
  obtain ⟨n,C,hC,h⟩:=hD 2
  refine ⟨n,2*C,by positivity,fun x v=>?_⟩
  change ‖S.translate x (D (S.translate (-x) v))‖≤_
  rw [S.translate_norm,mul_assoc]
  refine (S.resolution.norm_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [actualTranslate_p_eq] using h (S.translate (-x) v)
theorem ActualSeminormRegular.shift_cont {D:Module.End ℂ S.resolution.smooth}
    (hD:ActualSeminormRegular S D) (v:S.resolution.smooth):
    Continuous (fun x:Momentum=>(S.shiftCore x D v:H)):=by
  have h:Continuous (fun x:Momentum=>(D (S.translate (-x) v):H)):=by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨n,C,hC,h⟩:=hD 2
    have ht:= (actualTranslate_p_cont S n v (-x)).comp (continuous_neg.tendsto x)
    refine squeeze_zero (fun _=>norm_nonneg _) (fun y=>?_) (by simpa using ht.const_mul (2*C))
    rw [←Submodule.coe_sub,←map_sub]
    exact (S.resolution.norm_bound _).trans ((mul_le_mul_of_nonneg_left (h _) (by norm_num)).trans_eq (by ring))
  exact S.move_cont continuous_id h
#print axioms XuGap.ActualSeminormRegular.one
#print axioms XuGap.ActualSeminormRegular.add
#print axioms XuGap.ActualSeminormRegular.smul
#print axioms XuGap.ActualSeminormRegular.mul
#print axioms XuGap.ActualSeminormRegular.shift
#print axioms XuGap.ActualSeminormRegular.shift_bound
#print axioms XuGap.ActualSeminormRegular.shift_cont
end XuGap
