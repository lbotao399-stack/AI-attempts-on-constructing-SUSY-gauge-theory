import XuGap.NativeGridShift947
namespace XuGap.NativeGridPeriodicLp947
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridShift947 XuGap.NativeGridStep947
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem periodicIndex_measurable (n:ℕ) (hn:0<n) : Measurable (periodicIndex n hn) := by
  apply measurable_pi_lambda
  intro i
  let a : ℤ→Fin n := fun q=>⟨(q % (n:ℤ)).toNat,by
    have h0:=Int.emod_nonneg q (show (n:ℤ)≠0 by omega)
    have h1:=Int.emod_lt_of_pos q (show (0:ℤ)<n by omega)
    omega⟩
  have ha : Measurable a := measurable_of_countable a
  have hf : Measurable (fun x:Position=>⌊(n:ℝ)*x i⌋) :=
    (measurable_const.mul (measurable_pi_apply i)).floor
  exact ha.comp hf

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem periodicStep_measurable (n:ℕ) (hn:0<n) (v:Site n→E) :
    Measurable (periodicStep n hn v) := (measurable_of_countable v).comp (periodicIndex_measurable n hn)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCoord_continuous (i:Fin 4) (s:ℝ) : Continuous (shiftCoord i s) := by
  apply continuous_pi
  intro k
  by_cases h:k=i
  · subst k; simpa [shiftCoord] using (continuous_apply i).add (continuous_const (y:=s))
  · simpa [shiftCoord,Function.update_of_ne h] using (continuous_apply k : Continuous (fun x:Position=>x k))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem periodicStep_bound (n:ℕ) (hn:0<n) (v:Site n→E) (x:Position) :
    ‖periodicStep n hn v x‖≤∑ j:Site n,‖v j‖ := by
  unfold periodicStep
  exact Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ _)

theorem periodicStep_shift_memLp (n:ℕ) (hn:0<n) (v:Site n→E) (i:Fin 4) (s:ℝ) (p:ℝ≥0∞) :
    MemLp (fun x=>periodicStep n hn v (shiftCoord i s x)) p unitMeasure := by
  letI := unitMeasure_probability
  exact MemLp.of_bound ((periodicStep_measurable n hn v).comp (shiftCoord_continuous i s).measurable).aestronglyMeasurable
    _ (Filter.Eventually.of_forall (fun x=>periodicStep_bound n hn v _))

theorem periodicStep_memLp (n:ℕ) (hn:0<n) (v:Site n→E) (p:ℝ≥0∞) :
    MemLp (periodicStep n hn v) p unitMeasure := by
  letI := unitMeasure_probability
  exact MemLp.of_bound (periodicStep_measurable n hn v).aestronglyMeasurable _ (Filter.Eventually.of_forall (periodicStep_bound n hn v))

end
end XuGap.NativeGridPeriodicLp947
#print axioms XuGap.NativeGridPeriodicLp947.periodicIndex_measurable
#print axioms XuGap.NativeGridPeriodicLp947.periodicStep_measurable
#print axioms XuGap.NativeGridPeriodicLp947.shiftCoord_continuous
#print axioms XuGap.NativeGridPeriodicLp947.periodicStep_bound
#print axioms XuGap.NativeGridPeriodicLp947.periodicStep_shift_memLp
#print axioms XuGap.NativeGridPeriodicLp947.periodicStep_memLp
