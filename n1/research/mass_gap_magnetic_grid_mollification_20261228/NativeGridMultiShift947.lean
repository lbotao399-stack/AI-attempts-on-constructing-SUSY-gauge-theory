import XuGap.NativeGridPeriodicInvariance947
namespace XuGap.NativeGridMultiShift947
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947
open XuGap.NativeGridPeriodicLp947 XuGap.NativeGridPeriodicInvariance947
open XuGap.NativeGridTranslation947 XuGap.NativeGridTranslationBound947
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem shiftCoord_comm (i j:Fin 4) (s t:ℝ) (x:Position) :
    shiftCoord i s (shiftCoord j t x)=shiftCoord j t (shiftCoord i s x) := by
  funext k
  by_cases hki:k=i
  · subst k
    by_cases hij:i=j
    · subst j
      simp [shiftCoord]; ring
    · simp [shiftCoord,Function.update_of_ne hij]
  · by_cases hkj:k=j
    · subst k
      simp [shiftCoord,Function.update_of_ne hki]
    · simp [shiftCoord,Function.update_of_ne hki,Function.update_of_ne hkj]

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem periodicStep_unit_period (n:ℕ) (hn:0<n) (v:Site n→E) (i:Fin 4) (x:Position) :
    periodicStep n hn v (shiftCoord i 1 x)=periodicStep n hn v x := by
  unfold periodicStep
  rw [periodicIndex_unit_period]

/-- True scalar squared translation-difference function for one
coordinate, periodic in ALL four local chart coordinates. -/
def edgeDifference (n:ℕ) (hn:0<n) (v:Site n→E) (i:Fin 4) (s:ℝ) (x:Position) : ℝ :=
  ‖periodicStep n hn v (shiftCoord i s x)-periodicStep n hn v x‖^2

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem edgeDifference_unit_period (n:ℕ) (hn:0<n) (v:Site n→E) (i j:Fin 4) (s:ℝ) (x:Position) :
    edgeDifference n hn v i s (shiftCoord j 1 x)=edgeDifference n hn v i s x := by
  unfold edgeDifference
  rw [shiftCoord_comm,periodicStep_unit_period,periodicStep_unit_period]

theorem edgeDifference_measurable (n:ℕ) (hn:0<n) (v:Site n→E) (i:Fin 4) (s:ℝ) :
    Measurable (edgeDifference n hn v i s) :=
  (((periodicStep_measurable n hn v).comp (shiftCoord_continuous i s).measurable).sub
    (periodicStep_measurable n hn v)).norm.pow_const 2

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem edgeDifference_bound (n:ℕ) (hn:0<n) (v:Site n→E) (i:Fin 4) (s:ℝ) (x:Position) :
    ‖edgeDifference n hn v i s x‖ ≤ (2*∑ j:Site n,‖v j‖)^2 := by
  unfold edgeDifference
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h:= (norm_sub_le (periodicStep n hn v (shiftCoord i s x)) (periodicStep n hn v x)).trans (add_le_add (periodicStep_bound n hn v (shiftCoord i s x)) (periodicStep_bound n hn v x))
  rw [←two_mul] at h
  gcongr

def shiftPrefix (w:Position) (k:ℕ) (x:Position) : Position :=
  fun i=>x i+(if i.val<k then w i else 0)

theorem shiftPrefix_zero (w x:Position) : shiftPrefix w 0 x=x := by
  funext i; simp [shiftPrefix]

theorem shiftPrefix_four (w x:Position) : shiftPrefix w 4 x=x+w := by
  funext i; simp [shiftPrefix,i.isLt]

theorem shiftPrefix_succ (w x:Position) (k:ℕ) (hk:k<4) :
    shiftPrefix w (k+1) x=shiftCoord ⟨k,hk⟩ (w ⟨k,hk⟩) (shiftPrefix w k x) := by
  funext i
  by_cases hi:i=⟨k,hk⟩
  · subst i; simp [shiftPrefix,shiftCoord]
  · simp only [shiftPrefix,shiftCoord,Function.update_of_ne hi]
    have hv:i.val≠k := by intro h; exact hi (Fin.ext h)
    have he:(i.val<k+1)=(i.val<k):=propext (by omega)
    simp only [he]

theorem shiftPrefix_unit_period_comm (w x:Position) (k:ℕ) (i:Fin 4) :
    shiftPrefix w k (shiftCoord i 1 x)=shiftCoord i 1 (shiftPrefix w k x) := by
  funext j
  by_cases h:j=i
  · subst j; simp [shiftPrefix,shiftCoord]; ring
  · simp [shiftPrefix,shiftCoord,Function.update_of_ne h]

theorem shiftPrefix_continuous (w:Position) (k:ℕ) : Continuous (shiftPrefix w k) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).add continuous_const

theorem periodic_prefix_integral (f:Position→ℝ) (hf:Measurable f)
    (C:ℝ) (hb:∀ x,‖f x‖≤C) (hp:∀ i x,f (shiftCoord i 1 x)=f x)
    (w:Position) (k:ℕ) (hk:k≤4) :
    (∫ x,f (shiftPrefix w k x) ∂unitMeasure)=∫ x,f x ∂unitMeasure := by
  induction k generalizing f with
  | zero => simp [shiftPrefix_zero]
  | succ k ih =>
    have hk':k<4:=by omega
    simp_rw [shiftPrefix_succ w _ k hk']
    let g := fun x=>f (shiftCoord ⟨k,hk'⟩ (w ⟨k,hk'⟩) x)
    change (∫ x,g (shiftPrefix w k x) ∂unitMeasure)=_
    rw [ih g (hf.comp (shiftCoord_continuous _ _).measurable) (fun x=>hb _)
      (fun i x=>by unfold g; rw [shiftCoord_comm _ i,hp]) (by omega)]
    exact unit_integral_shift f _ _ hf C hb (hp _)

end
end XuGap.NativeGridMultiShift947
#print axioms XuGap.NativeGridMultiShift947.shiftCoord_comm
#print axioms XuGap.NativeGridMultiShift947.periodicStep_unit_period
#print axioms XuGap.NativeGridMultiShift947.edgeDifference_unit_period
#print axioms XuGap.NativeGridMultiShift947.edgeDifference_measurable
#print axioms XuGap.NativeGridMultiShift947.edgeDifference_bound
#print axioms XuGap.NativeGridMultiShift947.shiftPrefix_zero
#print axioms XuGap.NativeGridMultiShift947.shiftPrefix_four
#print axioms XuGap.NativeGridMultiShift947.shiftPrefix_succ
#print axioms XuGap.NativeGridMultiShift947.shiftPrefix_unit_period_comm
#print axioms XuGap.NativeGridMultiShift947.shiftPrefix_continuous
#print axioms XuGap.NativeGridMultiShift947.periodic_prefix_integral
