import XuGap.NativeGridTranslationBound947
import XuGap.NativeGridHaar947
import XuGap.MagneticNeutralRectangle947
namespace XuGap.NativeGridPeriodicInvariance947
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridHaar947 XuGap.MagneticNeutralRectangle947
open XuGap.NativeGridShift947 XuGap.NativeGridIntegerShift947 XuGap.NativeGridPeriodicLp947

theorem periodicIndex_unit_period (n:ℕ) (hn:0 < n) (i:Fin 4) (x:Position) :
    periodicIndex n hn (shiftCoord i 1 x)=periodicIndex n hn x := by
  have hn' : (n:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hn
  have h1:(n:ℝ)/(n:ℝ)=1 := div_self hn'
  rw [←h1,periodicIndex_grid_shift]
  funext k
  by_cases hk:k=i
  · subst k
    apply Fin.ext
    simp [shiftSite,Nat.add_mod_right,Nat.mod_eq_of_lt (periodicIndex n hn x i).isLt]
  · simp [shiftSite,Function.update_of_ne hk]

/-- Exact ordinary periodic one-coordinate integral invariance on
the actual native unit cube; genuine finite product Fubini and
periodicity, not a change of measure at the old magnetic seam. -/
theorem unit_integral_shift (f:Position→ℝ) (i:Fin 4) (s:ℝ)
    (hf:Measurable f) (C:ℝ) (hb:∀ x,‖f x‖≤C)
    (hp:∀ x,f (shiftCoord i 1 x)=f x) :
    (∫ x,f (shiftCoord i s x) ∂unitMeasure)=∫ x,f x ∂unitMeasure := by
  letI := interval_probability
  let μ := (Measure.pi (fun _:Fin 3=>intervalMeasure))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ) i).symm
  have he : MeasurePreserving e (intervalMeasure.prod μ) unitMeasure := by
    rw [unitMeasure_pi]
    exact (measurePreserving_piFinSuccAbove (fun _:Fin 4=>intervalMeasure) i).symm _
  rw [←he.integral_comp',←he.integral_comp']
  have hA : Integrable (fun z:ℝ×(Fin 3→ℝ)=>f (shiftCoord i s (e z))) (intervalMeasure.prod μ) := by
    apply MemLp.integrable (q:=1) (by norm_num)
    exact MemLp.of_bound ((hf.comp ((shiftCoord_continuous i s).measurable.comp e.measurable)).aestronglyMeasurable) C
      (Filter.Eventually.of_forall (fun z=>hb _))
  have hB : Integrable (fun z:ℝ×(Fin 3→ℝ)=>f (e z)) (intervalMeasure.prod μ) := by
    apply MemLp.integrable (q:=1) (by norm_num)
    exact MemLp.of_bound ((hf.comp e.measurable).aestronglyMeasurable) C (Filter.Eventually.of_forall (fun z=>hb _))
  rw [integral_prod_symm _ hA,integral_prod_symm _ hB]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hshift (t r:ℝ) : shiftCoord i r (e (t,y))=e (t+r,y) := by
    funext k
    by_cases hk:k=i
    · subst k
      simp [e,shiftCoord,MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq hk
      subst k
      simp [e,shiftCoord,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.succAbove_ne]
  have hper : Function.Periodic (fun t:ℝ=>f (e (t,y))) 1 := by
    intro t
    change f (e (t+1,y))=f (e (t,y))
    rw [←hshift]
    exact hp _
  simp_rw [hshift]
  unfold intervalMeasure
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  calc
    _ = ∫ x in s..1+s,f (e (x,y)) := by
      have h:=intervalIntegral.integral_comp_add_right (a:=0) (b:=1) (fun t:ℝ=>f (e (t,y))) s
      simpa only [zero_add] using h
    _ = _ := by simpa only [add_comm 1 s,zero_add] using hper.intervalIntegral_add_eq s 0

end
end XuGap.NativeGridPeriodicInvariance947
#print axioms XuGap.NativeGridPeriodicInvariance947.periodicIndex_unit_period
#print axioms XuGap.NativeGridPeriodicInvariance947.unit_integral_shift
