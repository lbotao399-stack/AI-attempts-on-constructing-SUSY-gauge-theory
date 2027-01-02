import ActualHistoryCompactBoxCore432
import Mathlib.Analysis.Complex.Schwarz
/-! Actual old variable history centered strip geometry. Every
real centered cube point has true sup-norm complex ball radius w
inside original actualHistoryComplexBox432 w. Uniform analytic
strip cap B gives true local modulus of continuity 2B/w, with no
period or finite-history cardinal loss. Used for Hden, not an
assumption of uniform complex inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Metric Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryBandStripBall432(w:ℝ)(hw:0<w)(x:Fin 4→ℝ)
    (hx:∀i,|x i|≤Real.pi):
    ball (actualHistoryRealEmbed432 x) w⊆actualHistoryComplexBox432 w:=by
  intro z hz
  change ∀i,|(z i).re|<Real.pi+w ∧ |(z i).im|<w
  have hzN:‖z-actualHistoryRealEmbed432 x‖<w:=by simpa [Metric.mem_ball,dist_eq_norm] using hz
  intro i
  have hi:‖z i-(x i:ℂ)‖<w:=lt_of_le_of_lt
    (norm_le_pi_norm (z-actualHistoryRealEmbed432 x) i) hzN
  have hR:|(z i).re-x i|<w:=lt_of_le_of_lt (by
    simpa using Complex.abs_re_le_norm (z i-(x i:ℂ))) hi
  have hI:|(z i).im|<w:=lt_of_le_of_lt (by
    simpa using Complex.abs_im_le_norm (z i-(x i:ℂ))) hi
  refine ⟨?_,hI⟩
  calc
    |(z i).re|=|((z i).re-x i)+x i|:=by congr 1;ring
    _≤|(z i).re-x i|+|x i|:=abs_add_le _ _
    _<Real.pi+w:=by linarith [hx i]

theorem actualOldOrdinaryBandStripSchwarz432(F:HistMomentum→ℂ)(w B:ℝ)
    (hw:0<w)(hB0:0≤B)(hA:DifferentiableOn ℂ F (actualHistoryComplexBox432 w))
    (hB:∀z∈actualHistoryComplexBox432 w,‖F z‖≤B)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(z:HistMomentum)
    (hz:‖z-actualHistoryRealEmbed432 x‖<w):
    ‖F z-F (actualHistoryRealEmbed432 x)‖≤(2*B/w)*‖z-actualHistoryRealEmbed432 x‖:=by
  let c:=actualHistoryRealEmbed432 x
  have hsub:=actualOldOrdinaryBandStripBall432 w hw x hx
  have hd:DifferentiableOn ℂ F (ball c w):=hA.mono hsub
  have hc:c∈ball c w:=Metric.mem_ball_self hw
  have hm:MapsTo F (ball c w) (closedBall (F c) (2*B)):=by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      _≤‖F z‖+‖F c‖:=norm_sub_le _ _
      _≤B+B:=add_le_add (hB z (hsub hz)) (hB c (hsub hc))
      _=2*B:=by ring
  have h:=Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (show z∈ball c w by simpa [Metric.mem_ball,dist_eq_norm,c] using hz)
  simpa [dist_eq_norm,c] using h
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandStripBall432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBandStripSchwarz432
