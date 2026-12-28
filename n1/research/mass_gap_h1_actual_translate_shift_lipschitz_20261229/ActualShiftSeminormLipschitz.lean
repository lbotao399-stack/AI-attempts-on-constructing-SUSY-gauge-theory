import XuGap.ActualTranslateSeminormLipschitz
import XuGap.ActualSeminormRegular
noncomputable section
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualTranslate_zero_core (v:S.resolution.smooth):S.translate 0 v=v:=by
  apply Subtype.ext
  change S.move 0 v=v
  rw [S.move_zero,ContinuousLinearMap.one_apply]
omit [CompleteSpace H] in
theorem ActualSeminormRegular.shift_lipschitz {A:Module.End ℂ S.resolution.smooth}
    (hA:ActualSeminormRegular S A) (m:ℕ):
    ∃ q:ℕ,∃ C:ℝ,0≤C∧∀ x:Momentum,∀ v:S.resolution.smooth,
      S.resolution.pieces.p m (S.shiftCore x A v-A v)≤C*‖x‖*S.resolution.pieces.p q v:=by
  obtain ⟨a,c,hc,h⟩:=hA m
  obtain ⟨b,d,hd,h'⟩:=hA (m+1)
  refine ⟨max (a+1) b,4*(c+d),by positivity,fun x v=>?_⟩
  let p:=S.resolution.pieces.p
  have hz (u:S.resolution.smooth):S.translate 0 u=u:=actualTranslate_zero_core S u
  have hi:p m (S.translate x (A (S.translate (-x) v))-S.translate x (A v))≤
      (4*c)*‖x‖*p (a+1) v:=by
    have hs:S.translate x (A (S.translate (-x) v)-A v)=
      S.translate x (A (S.translate (-x) v))-S.translate x (A v):=
      map_sub (S.moveCore x) _ _
    rw [←hs]
    rw [actualTranslate_p_eq,←map_sub]
    have he:=h (S.translate (-x) v-v)
    have ht:=actualTranslate_p_lipschitz S (-x) 0 a v
    rw [hz,sub_zero,norm_neg] at ht
    exact (he.trans (mul_le_mul_of_nonneg_left ht hc)).trans_eq (by ring)
  have hj:p m (S.translate x (A v)-A v)≤(4*d)*‖x‖*p b v:=by
    have ht:=actualTranslate_p_lipschitz S x 0 m (A v)
    rw [hz,sub_zero] at ht
    exact (ht.trans (mul_le_mul_of_nonneg_left (h' v) (by positivity))).trans_eq (by ring)
  change p m (S.translate x (A (S.translate (-x) v))-A v)≤_
  rw [show S.translate x (A (S.translate (-x) v))-A v=
      (S.translate x (A (S.translate (-x) v))-S.translate x (A v))+
       (S.translate x (A v)-A v) by abel]
  refine (map_add_le_add _ _ _).trans ((add_le_add hi hj).trans ?_)
  calc
    _≤(4*c)*‖x‖*p (max (a+1) b) v+(4*d)*‖x‖*p (max (a+1) b) v:=
      add_le_add (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_left _ _) v) (by positivity))
        (mul_le_mul_of_nonneg_left (S.resolution.pieces.mono (le_max_right _ _) v) (by positivity))
    _=_:=by ring
#print axioms XuGap.actualTranslate_zero_core
#print axioms XuGap.ActualSeminormRegular.shift_lipschitz
end XuGap
