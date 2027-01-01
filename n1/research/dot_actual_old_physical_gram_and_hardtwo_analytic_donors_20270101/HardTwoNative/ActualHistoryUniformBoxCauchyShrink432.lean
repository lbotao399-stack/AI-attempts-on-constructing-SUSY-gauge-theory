import ActualHistoryUniformPoleAnalytic432
import ActualModifiedHistoryMetricCompactBox432
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

/-! Uniform Cauchy/Schwarz derivative and real-lower transfer
on the literal actual physical momentum box. A bound constant
is shared before the whole history choice, so width does not
shrink with depth. This analytic helper will be instantiated
with literal a,b,Ghat,h and actual modifier. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Topology

theorem actualHistoryComplexBoxConvex432 (w:ℝ):
    Convex ℝ (actualHistoryComplexBox432 w):=by
  let R (i:Fin 4):HistMomentum→ₗ[ℝ]ℝ:=Complex.reCLM.toLinearMap.comp (LinearMap.proj i)
  let I (i:Fin 4):HistMomentum→ₗ[ℝ]ℝ:=Complex.imCLM.toLinearMap.comp (LinearMap.proj i)
  have hEq:actualHistoryComplexBox432 w=
      ⋂i:Fin 4,(R i) ⁻¹' Set.Ioo (-Real.pi-w) (Real.pi+w)∩
        (I i) ⁻¹' Set.Ioo (-w) w:=by
    ext p
    simp only [actualHistoryComplexBox432,R,I,mem_setOf_eq,mem_iInter,mem_inter_iff,mem_preimage,mem_Ioo,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.proj_apply,Complex.reCLM_apply,Complex.imCLM_apply,abs_lt]
    constructor <;> intro h i <;> specialize h i <;> exact ⟨⟨by linarith [h.1.1],h.1.2⟩,h.2⟩
  rw [hEq]
  apply convex_iInter
  intro i
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

theorem actualHistorySmallBallInside432 (w:ℝ)(hw:0<w)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2)):
    Metric.ball p (w/4)⊆actualHistoryComplexBox432 w:=by
  intro q hq i
  have hd:dist q p<w/4:=hq
  have hdi:‖q i-p i‖<w/4:=by
    rw [←dist_eq_norm]
    exact (dist_pi_lt_iff (by positivity : 0<w/4)).mp hd i
  have hre:|(q i).re-(p i).re|<w/4:=
    (show |(q i).re-(p i).re|≤‖q i-p i‖ by
      simpa using Complex.abs_re_le_norm (q i-p i)).trans_lt hdi
  have him:|(q i).im-(p i).im|<w/4:=
    (show |(q i).im-(p i).im|≤‖q i-p i‖ by
      simpa using Complex.abs_im_le_norm (q i-p i)).trans_lt hdi
  constructor
  · calc
      _≤|(p i).re|+|(q i).re-(p i).re|:=by
        have h:=abs_add_le (p i).re ((q i).re-(p i).re)
        rwa [show (p i).re+((q i).re-(p i).re)=(q i).re by ring] at h
      _<_:=by linarith [(hp i).1]
  · calc
      _≤|(p i).im|+|(q i).im-(p i).im|:=by
        have h:=abs_add_le (p i).im ((q i).im-(p i).im)
        rwa [show (p i).im+((q i).im-(p i).im)=(q i).im by ring] at h
      _<_:=by linarith [(hp i).2]

theorem actualHistoryUniformFDerivBound432
    (f:HistMomentum→ℂ)(w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2)):
    ‖fderiv ℂ f p‖≤8*M/w:=by
  have hsub:=actualHistorySmallBallInside432 w hw p hp
  have hd:DifferentiableOn ℂ f (Metric.ball p (w/4)):=by
    intro q hq
    exact (hA q (hsub hq)).differentiableAt.differentiableWithinAt
  have hp0:p∈actualHistoryComplexBox432 w:=hsub (Metric.mem_ball_self (by positivity))
  have hm:MapsTo f (Metric.ball p (w/4)) (Metric.closedBall (f p) (2*M)):=by
    intro q hq
    change dist (f q) (f p)≤2*M
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB q (hsub hq),hB p hp0])
  have hb:=Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm (by positivity:0<w/4)
  calc
    _≤2*M/(w/4):=hb
    _=_:=by ring

def actualHistoryUniformShrinkWidth432 (w M m:ℝ):ℝ:=min (w/4) (m*w/(32*(M+1)))

/-- Uniform real lower propagates into one explicitly common smaller
complex box (same physical Re cube shrink). -/
theorem actualHistoryUniformRealLowerAtWidth432
    (f:HistMomentum→ℂ)(w M m:ℝ)(hw:0<w)(hM:0≤M)(hm:0<m)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p)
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
    exact (hA x (actualHistorySmallBallInside432 w hw x hx (Metric.mem_ball_self (by positivity)))).differentiableAt
  have hder:∀x∈actualHistoryComplexBox432 (w/2),‖fderiv ℂ f x‖≤8*M/w:=
    fun x hx=>actualHistoryUniformFDerivBound432 f w M hw hM hA hB x hx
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

theorem actualHistoryUniformRealLowerShrink432
    (f:HistMomentum→ℂ)(w M m:ℝ)(hw:0<w)(hM:0≤M)(hm:0<m)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤M)
    (hR:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→m≤‖f p‖):
    ∃v:ℝ,0<v∧v≤w/2∧∀p∈actualHistoryComplexBox432 v,m/2≤‖f p‖:=
  ⟨actualHistoryUniformShrinkWidth432 w M m,
    actualHistoryUniformRealLowerAtWidth432 f w M m hw hM hm hA hB hR⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryUniformRealLowerAtWidth432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryUniformRealLowerShrink432
