import ActualHistoryAnalyticDivJointAnalytic432
import ActualHistoryMomentumPartialAnalytic432
import ActualHistoryUniformBoxCauchyShrink432
import ActualOldNativeAliasThinBox432

/-! Uniform bound for the actual removable Laurent division
denominator inverse on a fixed compact momentum ball containing
the physical thin box. This is pure finite-dimensional analysis,
independent of L and all old history choices. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory

theorem actualOldNativeLiftBallDomain432:
    ActualHistLiftLocalDomain432 (Metric.ball (0:HistMomentum) (2*Real.pi)):=by
  constructor
  · exact Metric.isOpen_ball
  · intro p hp a
    have hp':‖p‖<2*Real.pi:=by simpa [Metric.mem_ball,dist_zero_right] using hp
    have hnorm:‖Function.update p a 0‖≤‖p‖:=by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
      intro i
      by_cases hi:i=a
      · subst i;simp
      · rw [Function.update_of_ne hi]
        exact norm_le_pi_norm p i
    simpa [Metric.mem_ball,dist_zero_right] using hnorm.trans_lt hp'
  · intro p hp a t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hp':‖p‖<2*Real.pi:=by simpa [Metric.mem_ball,dist_zero_right] using hp
    have hnorm:‖histMomentumLine p a t‖≤‖p‖:=by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
      intro i
      by_cases hi:i=a
      · subst i
        simp only [histMomentumLine,Function.update_self,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg (p a)) ht.2).trans (norm_le_pi_norm p a)
      · rw [histMomentumLine,Function.update_of_ne hi]
        exact norm_le_pi_norm p i
    simpa [Metric.mem_ball,dist_zero_right] using hnorm.trans_lt hp'
  · intro p hp a
    have hp':‖p‖<2*Real.pi:=by simpa [Metric.mem_ball,dist_zero_right] using hp
    exact ((Complex.abs_re_le_norm (p a)).trans (norm_le_pi_norm p a)).trans_lt hp'

theorem actualOldNativeDivCoordinateEq432(ε:ℤ)(a:Fin 4)(p:HistMomentum):
    histAnalyticDiv ε a (fun q=>q a) p=
      (((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹:=by
  unfold histAnalyticDiv
  have h:∀q:HistMomentum,histMomentumPartial (fun q=>q a) a q=1:=by
    intro q
    simp [histMomentumPartial,deriv_id]
  simp_rw [h]
  simp [intervalIntegral.integral_const]

theorem actualOldNativeDivUniformDenomInvBound432:
    ∃C:ℝ,0<C∧∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤C:=by
  let D:=Metric.ball (0:HistMomentum) (2*Real.pi)
  let K:=Metric.closedBall (0:HistMomentum) 6
  have hKD:K⊆D:=by
    intro p hp
    have hh:‖p‖≤6:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hp
    simpa [D,Metric.mem_ball,dist_zero_right] using hh.trans_lt (by linarith [Real.pi_gt_three]:6<2*Real.pi)
  let f:Bool→Fin 4→HistMomentum→ℝ:=fun b a p=>
    ‖histAnalyticDiv (if b then (1:ℤ) else -1) a (fun q=>q a) p‖
  have hcont:∀b a,ContinuousOn (f b a) K:=by
    intro b a
    have hε:(if b then (1:ℤ) else -1)=1∨(if b then (1:ℤ) else -1)= -1:=by cases b <;> simp
    have hA:=actualHistoryAnalyticDivJointAnalytic432 _ hε D actualOldNativeLiftBallDomain432
      (fun q=>q a) (fun p _=>actualHistCoordAnalyticAt432 a p) a
    exact ((hA.continuousOn.norm).mono hKD)
  have hcompact:IsCompact K:=isCompact_closedBall _ _
  have hnon:K.Nonempty:=⟨0,by simp [K]⟩
  have hMax:∀b a,∃m:ℝ,0≤m∧∀p∈K,f b a p≤m:=by
    intro b a
    obtain ⟨p,hp,hmax⟩:=hcompact.exists_isMaxOn hnon (hcont b a)
    exact ⟨f b a p,norm_nonneg _,fun q hq=>hmax hq⟩
  classical
  choose m hm hbound using hMax
  let C:=1+∑b:Bool,∑a:Fin 4,m b a
  have hC:0<C:=by unfold C;have h:0≤∑b:Bool,∑a:Fin 4,m b a:=Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun a _=>(hm b a)));linarith
  refine ⟨C,hC,?_⟩
  intro ε hε a p hp
  have hpK:p∈K:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hp
  have hc:∀b:Bool,f b a p≤C:=by
    intro b
    calc
      _≤m b a:=hbound b a p hpK
      _≤∑a':Fin 4,m b a':=Finset.single_le_sum (fun i _=>hm b i) (Finset.mem_univ a)
      _≤∑b':Bool,∑a':Fin 4,m b' a':=
        Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun i _=>hm j i)) (Finset.mem_univ b)
      _≤C:=by unfold C;linarith
  rcases hε with rfl|rfl
  · simpa [f,actualOldNativeDivCoordinateEq432] using hc true
  · simpa [f,actualOldNativeDivCoordinateEq432] using hc false

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDivUniformDenomInvBound432
