import XuGap.NativeGridPeriodicInvariance947
import XuGap.NativeDonorSpinBridge947
import XuGap.NativeReflectedP947
namespace XuGap.NativeReflectedMeasure947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridHaar947 XuGap.NativeGridShift947
open XuGap.NativeGridPeriodicInvariance947 XuGap.MagneticNeutralRectangle947
open XuGap.NativePTransitions947 XuGap.NativeReflectedP947
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947

def reflectCoord (i:Fin 4) (x:Position):Position:=fun j=>if j=i then -x j else x j

theorem reflectCoord_continuous (i:Fin 4):Continuous (reflectCoord i):=by
  apply continuous_pi
  intro j
  by_cases hj:j=i
  · simpa [reflectCoord,hj] using (continuous_apply j : Continuous (fun x:Position=>x j)).neg
  · simpa [reflectCoord,hj] using (continuous_apply j : Continuous (fun x:Position=>x j))

/-- Exact reflection on the original half-open unit Haar cube for a
periodic scalar density (e.g. norm² of a magnetic section, whose
transition is unitary). No artificial periodic spin section. -/
theorem unit_integral_reflect (f:Position→ℝ) (i:Fin 4)
    (hf:Measurable f) (C:ℝ) (hb:∀ x,‖f x‖≤C)
    (hp:∀ x,f (shiftCoord i 1 x)=f x):
    (∫ x,f (reflectCoord i x)∂unitMeasure)=∫ x,f x∂unitMeasure:=by
  letI:=interval_probability
  let μ:=(Measure.pi (fun _:Fin 3=>intervalMeasure))
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ) i).symm
  have he:MeasurePreserving e (intervalMeasure.prod μ) unitMeasure:=by
    rw [unitMeasure_pi]
    exact (measurePreserving_piFinSuccAbove (fun _:Fin 4=>intervalMeasure) i).symm _
  rw [←he.integral_comp',←he.integral_comp']
  have hA:Integrable (fun z:ℝ×(Fin 3→ℝ)=>f (reflectCoord i (e z))) (intervalMeasure.prod μ):=by
    apply MemLp.integrable (q:=1) (by norm_num)
    exact MemLp.of_bound ((hf.comp ((reflectCoord_continuous i).measurable.comp e.measurable)).aestronglyMeasurable) C
      (Filter.Eventually.of_forall (fun z=>hb _))
  have hB:Integrable (fun z:ℝ×(Fin 3→ℝ)=>f (e z)) (intervalMeasure.prod μ):=by
    apply MemLp.integrable (q:=1) (by norm_num)
    exact MemLp.of_bound ((hf.comp e.measurable).aestronglyMeasurable) C (Filter.Eventually.of_forall (fun z=>hb _))
  rw [integral_prod_symm _ hA,integral_prod_symm _ hB]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have href(t:ℝ):reflectCoord i (e (t,y))=e (-t,y):=by
    funext k
    by_cases hk:k=i
    · subst k
      simp [e,reflectCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq hk
      subst k
      simp [e,reflectCoord,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.succAbove_ne]
  have hshift(t r:ℝ):shiftCoord i r (e (t,y))=e (t+r,y):=by
    funext k
    by_cases hk:k=i
    · subst k
      simp [e,shiftCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq hk
      subst k
      simp [e,shiftCoord,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.succAbove_ne]
  have hper:Function.Periodic (fun t:ℝ=>f (e (t,y))) 1:=by
    intro t
    change f (e (t+1,y))=f (e (t,y))
    rw [←hshift]
    exact hp _
  simp_rw [href]
  unfold intervalMeasure
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1=ᵐ[volume] Ioc 0 1)]
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  calc
    _=∫ t in (-1:ℝ)..0,f (e (t,y)):=by
      simpa using (intervalIntegral.integral_comp_neg (a:=0) (b:=1) (fun t:ℝ=>f (e (t,y))))
    _=_:=by
      have h:=hper.intervalIntegral_add_eq (-1) 0
      norm_num at h
      exact h

theorem reflected_spin_mass (u:Position→Spin)
    (hMeas:Measurable (fun x=>‖u x‖^2)) (C:ℝ) (hBound:∀ x,‖(‖u x‖^2:ℝ)‖≤C)
    (hPer:∀ x,‖u (shiftCoord 2 1 x)‖^2=‖u x‖^2):
    (∫ x,‖bridge (reflectSpin (u (R x)))‖^2∂unitMeasure)=
      ∫ x,‖u x‖^2∂unitMeasure:=by
  have hn(x:Position):‖bridge (reflectSpin (u (R x)))‖^2=‖u (R x)‖^2:=by
    have h:=bridge_inner (reflectSpin (u (R x))) (reflectSpin (u (R x)))
    have h':=reflectSpin_inner (u (R x)) (u (R x))
    rw [h'] at h
    have hr:=congrArg Complex.re h
    rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ]
    exact hr
  simp_rw [hn]
  exact unit_integral_reflect (fun x=>‖u x‖^2) 2 hMeas C hBound hPer

end
end XuGap.NativeReflectedMeasure947
#print axioms XuGap.NativeReflectedMeasure947.reflectCoord_continuous
#print axioms XuGap.NativeReflectedMeasure947.unit_integral_reflect
#print axioms XuGap.NativeReflectedMeasure947.reflected_spin_mass
