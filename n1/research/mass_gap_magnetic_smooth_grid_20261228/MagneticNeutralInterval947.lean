import XuGap.MagneticNeutralCircle947
import XuGap.NativeGridHaar947
namespace XuGap.MagneticNeutralInterval947
noncomputable section
open MeasureTheory Topology
open XuGap.MagneticNeutralCircle947 XuGap.NativeGridHaar947
open scoped ENNReal

theorem periodic_lift_continuous (f:ℝ→ℂ) (h:Function.Periodic f 1) (hf:Continuous f) :
    Continuous (h.lift:UnitAddCircle→ℂ) := by
  have hq : IsQuotientMap (fun x:ℝ=>(x:UnitAddCircle)) := QuotientAddGroup.isQuotientMap_mk _
  apply hq.continuous_iff.mpr
  have he : (h.lift:UnitAddCircle→ℂ) ∘ (fun x:ℝ=>(x:UnitAddCircle))=f := by
    funext x; exact h.lift_coe x
  rw [he]
  exact hf

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual Haar push-forward applies to continuous functions without
assuming that the global circle quotient is a measurable embedding. -/
theorem interval_haar_integral (g:UnitAddCircle→E) (hg:Continuous g) :
    (∫ x,g (x:UnitAddCircle) ∂intervalMeasure)=∫ y,g y ∂AddCircle.haarAddCircle := by
  rw [←interval_to_haar.map_eq]
  exact (integral_map interval_to_haar.measurable.aemeasurable hg.aestronglyMeasurable).symm

/-- Neutral actual real coordinate on the half-open unit chart has the
same Fourier floor as the Haar direction, with the same normalization. -/
theorem neutral_interval_floor (f f':ℝ→ℂ) (hf:Continuous f) (hf':Continuous f')
    (hp:Function.Periodic f 1) (hp':Function.Periodic f' 1)
    (hd:∀ x,HasDerivAt f (f' x) x) :
    (2*Real.pi)^2*(∫ x,‖f x-(∫ t,f t ∂intervalMeasure)‖^2 ∂intervalMeasure)≤
      ∫ x,‖f' x‖^2 ∂intervalMeasure := by
  let F : UnitAddCircle→ℂ := hp.lift
  let F' : UnitAddCircle→ℂ := hp'.lift
  have hF : Continuous F := periodic_lift_continuous f hp hf
  have hF' : Continuous F' := periodic_lift_continuous f' hp' hf'
  have hd' (x:ℝ) : HasDerivAt (fun t:ℝ=>F (t:UnitAddCircle)) (F' (x:UnitAddCircle)) x := by
    unfold F F'
    simp_rw [Function.Periodic.lift_coe]
    exact hd x
  have h:=neutral_circle_floor F F' hF hF' hd'
  have hm : (∫ t,f t ∂intervalMeasure)=circleMean F := by
    unfold circleMean
    rw [←interval_haar_integral F hF]
    rfl
  rw [←interval_haar_integral (fun y=>‖F y-circleMean F‖^2)
    ((hF.sub continuous_const).norm.pow 2),←interval_haar_integral (fun y=>‖F' y‖^2) (hF'.norm.pow 2),←hm] at h
  exact h

end
end XuGap.MagneticNeutralInterval947
#print axioms XuGap.MagneticNeutralInterval947.periodic_lift_continuous
#print axioms XuGap.MagneticNeutralInterval947.interval_haar_integral
#print axioms XuGap.MagneticNeutralInterval947.neutral_interval_floor
