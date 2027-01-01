import ActualOldNativeCpreDerivativeCap432
import ActualHistoryUniformBoxCauchyShrink432

/-! Same before-L Cauchy strip shrink with complex differentiability
sufficing, rather than an unproved multivariable analyticity of
the literal anti-linear reflection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Metric
theorem actualOldNativeDifferentiableUniformRealLowerAtWidth432
    (f:HistMomentum→ℂ)(w M m:ℝ)(hw:0<w)(hM:0≤M)(hm:0<m)
    (hA:∀p∈actualHistoryComplexBox432 w,DifferentiableAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤M)
    (hR:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→m≤‖f p‖):
    let v:=actualHistoryUniformShrinkWidth432 w M m
    0<v∧v≤w/2∧∀p∈actualHistoryComplexBox432 v,m/2≤‖f p‖:=by
  let v:=actualHistoryUniformShrinkWidth432 w M m
  have hv:0<v:=lt_min (by positivity) (by positivity)
  have hvw:v≤w/2:=(min_le_left _ _).trans (by linarith)
  refine ⟨hv,hvw,?_⟩
  intro p hp
  let q:=actualHistoryRealProjection432 p
  have hP:p∈actualHistoryComplexBox432 (w/2):=fun i=>
    ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le hvw⟩
  have hQ:q∈actualHistoryComplexBox432 (w/2):=by
    intro i
    exact ⟨by simpa [q,actualHistoryRealProjection432,actualHistoryRealEmbed432] using (hP i).1,
      by dsimp [q,actualHistoryRealProjection432,actualHistoryRealEmbed432]; simp; positivity⟩
  have hQw:q∈actualHistoryComplexBox432 w:=
    actualHistorySmallBallInside432 w hw q hQ (Metric.mem_ball_self (by positivity))
  have hreal:∀i,(q i).im=0:=by intro i; simp [q,actualHistoryRealProjection432,actualHistoryRealEmbed432]
  have hd:∀x∈actualHistoryComplexBox432 (w/2),DifferentiableAt ℂ f x:=by
    intro x hx
    exact (hA x (actualHistorySmallBallInside432 w hw x hx (Metric.mem_ball_self (by positivity))))
  have hder:∀x∈actualHistoryComplexBox432 (w/2),‖fderiv ℂ f x‖≤8*M/w:=
    fun x hx=>actualOldNativeDifferentiableBoxFDerivCap432 f w M hw hM hA hB x hx
  have hLip:‖f p-f q‖≤(8*M/w)*‖p-q‖:=
    (actualHistoryComplexBoxConvex432 (w/2)).norm_image_sub_le_of_norm_fderiv_le hd hder hQ hP
  have hdist:‖p-q‖<v:=by
    rw [←dist_eq_norm]
    apply (dist_pi_lt_iff hv).mpr
    intro i
    dsimp [q]
    rw [actualHistoryRealProjectionDistance432]
    exact (hp i).2
  have hfee:(8*M/w)*v≤m/4:=by
    have hV:v≤m*w/(32*(M+1)):=min_le_right _ _
    have hC:0≤8*M/w:=by positivity
    calc
      _≤(8*M/w)*(m*w/(32*(M+1))):=mul_le_mul_of_nonneg_left hV hC
      _=m*M/(4*(M+1)):=by field_simp [hw.ne']; ring
      _≤_:=by
        apply (div_le_iff₀ (by positivity : 0<4*(M+1))).mpr
        nlinarith
  have hdiff:‖f p-f q‖≤m/4:=hLip.trans
    ((mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans hfee)
  have hlow:=hR q hQw hreal
  have htri:‖f q‖≤‖f p‖+‖f p-f q‖:=by
    calc
      _=‖f p-(f p-f q)‖:=by rw [sub_sub_cancel]
      _≤_:=norm_sub_le _ _
  linarith


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDifferentiableUniformRealLowerAtWidth432
