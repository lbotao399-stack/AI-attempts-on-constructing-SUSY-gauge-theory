import XuGap.NativeGridMultiShift947
namespace XuGap.NativeGridFourShift947
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridShift947 XuGap.NativeGridMultiShift947
open XuGap.NativeGridPeriodicLp947 XuGap.NativeGridTranslation947 XuGap.NativeGridTranslationBound947
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem norm_four_step_sq (a b c d e:E) :
    ‖e-a‖^2≤4*(‖b-a‖^2+‖c-b‖^2+‖d-c‖^2+‖e-d‖^2) := by
  have he : e-a=(b-a)+(c-b)+(d-c)+(e-d):=by abel
  have h:‖e-a‖≤‖b-a‖+‖c-b‖+‖d-c‖+‖e-d‖ := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
  have hs : ‖e-a‖^2≤(‖b-a‖+‖c-b‖+‖d-c‖+‖e-d‖)^2 := by gcongr
  nlinarith only [hs,sq_nonneg (‖b-a‖-‖c-b‖),sq_nonneg (‖b-a‖-‖d-c‖),sq_nonneg (‖b-a‖-‖e-d‖),
    sq_nonneg (‖c-b‖-‖d-c‖),sq_nonneg (‖c-b‖-‖e-d‖),sq_nonneg (‖d-c‖-‖e-d‖)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem four_translation_pointwise (n:ℕ) (hn:0<n) (v:Site n→E) (w x:Position) :
    ‖periodicStep n hn v (x+w)-periodicStep n hn v x‖^2≤
      4*∑ i:Fin 4,edgeDifference n hn v i (w i) (shiftPrefix w i.val x) := by
  have h:=norm_four_step_sq (periodicStep n hn v (shiftPrefix w 0 x))
    (periodicStep n hn v (shiftPrefix w 1 x)) (periodicStep n hn v (shiftPrefix w 2 x))
    (periodicStep n hn v (shiftPrefix w 3 x)) (periodicStep n hn v (shiftPrefix w 4 x))
  rw [shiftPrefix_zero,shiftPrefix_four] at h
  rw [Fin.sum_univ_four]
  have he (i:Fin 4) :
      edgeDifference n hn v i (w i) (shiftPrefix w i.val x)=
      ‖periodicStep n hn v (shiftPrefix w (i.val+1) x)-periodicStep n hn v (shiftPrefix w i.val x)‖^2 := by
    unfold edgeDifference
    rw [shiftPrefix_succ w x i.val i.isLt]
  rw [he 0,he 1,he 2,he 3]
  change ‖periodicStep n hn v (x+w)-periodicStep n hn v x‖^2≤4*(‖periodicStep n hn v (shiftPrefix w 1 x)-periodicStep n hn v (shiftPrefix w 0 x)‖^2+‖periodicStep n hn v (shiftPrefix w 2 x)-periodicStep n hn v (shiftPrefix w 1 x)‖^2+‖periodicStep n hn v (shiftPrefix w 3 x)-periodicStep n hn v (shiftPrefix w 2 x)‖^2+‖periodicStep n hn v (shiftPrefix w 4 x)-periodicStep n hn v (shiftPrefix w 3 x)‖^2)
  rw [shiftPrefix_zero,shiftPrefix_four]
  exact h

theorem edge_prefix_integrable (n:ℕ) (hn:0<n) (v:Site n→E) (w:Position) (i:Fin 4) :
    Integrable (fun x=>edgeDifference n hn v i (w i) (shiftPrefix w i.val x)) unitMeasure := by
  letI := unitMeasure_probability
  apply MemLp.integrable (q:=1) (by norm_num)
  exact MemLp.of_bound ((edgeDifference_measurable n hn v i (w i)).comp (shiftPrefix_continuous w i.val).measurable).aestronglyMeasurable
    _ (Filter.Eventually.of_forall (fun x=>edgeDifference_bound n hn v i (w i) _))

/-- Actual four coordinate translation in a compact local chart,
with all intermediate shift integrals identified back to the same
probability measure by periodicity and exact product Fubini. -/
theorem four_translation_bound (n:ℕ) (hn:0<n) (v:Site n→E) (w:Position)
    (hw:∀ i,0≤w i) :
    (∫ x,‖periodicStep n hn v (x+w)-periodicStep n hn v x‖^2 ∂unitMeasure)≤
      8*(‖w‖+1/(n:ℝ))^2*(1/(n:ℝ))^2*∑ i:Fin 4,latticeEdgeEnergy n hn i v := by
  letI := unitMeasure_probability
  have hshift : MemLp (fun x=>periodicStep n hn v (x+w)) 2 unitMeasure := by
    exact MemLp.of_bound ((periodicStep_measurable n hn v).comp (show Continuous (fun x:Position=>x+w) from continuous_id.add continuous_const).measurable).aestronglyMeasurable
      _ (Filter.Eventually.of_forall (fun x=>periodicStep_bound n hn v _))
  have hI := (hshift.sub (periodicStep_memLp n hn v 2)).integrable_norm_pow (by norm_num)
  have hJ := (integrable_finset_sum Finset.univ (fun i _=>edge_prefix_integrable n hn v w i)).const_mul 4
  have hmono := integral_mono hI hJ (four_translation_pointwise n hn v w)
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>edge_prefix_integrable n hn v w i)] at hmono
  have hprefix (i:Fin 4) : (∫ x,edgeDifference n hn v i (w i) (shiftPrefix w i.val x) ∂unitMeasure)=
      ∫ x,edgeDifference n hn v i (w i) x ∂unitMeasure :=
    periodic_prefix_integral _ (edgeDifference_measurable n hn v i (w i)) _
      (edgeDifference_bound n hn v i (w i)) (fun j x=>edgeDifference_unit_period n hn v i j (w i) x) w i.val i.isLt.le
  simp_rw [hprefix] at hmono
  have he (i:Fin 4) : (∫ x,edgeDifference n hn v i (w i) x ∂unitMeasure)≤
      2*(‖w‖+1/(n:ℝ))^2*(1/(n:ℝ))^2*latticeEdgeEnergy n hn i v := by
    have h:=periodic_step_translation_bound n hn i (w i) (hw i) v
    apply h.trans
    have hw' : w i≤‖w‖ := by
      rw [←Real.norm_of_nonneg (hw i)]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mp le_rfl i
    have hwi:=hw i
    gcongr
    exact latticeEdgeEnergy_nonneg _ _ _ _
  have hh:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>he i)
  rw [←Finset.mul_sum] at hh
  have h:=hmono.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  convert h using 1
  ring

end
end XuGap.NativeGridFourShift947
#print axioms XuGap.NativeGridFourShift947.norm_four_step_sq
#print axioms XuGap.NativeGridFourShift947.four_translation_pointwise
#print axioms XuGap.NativeGridFourShift947.edge_prefix_integrable
#print axioms XuGap.NativeGridFourShift947.four_translation_bound
