import XuGap.ActualD01JointBorelMask
namespace XuGap.ActualD01PositiveBorelMask
noncomputable section
open scoped Matrix ComplexOrder Matrix.L2OpNorm Topology BigOperators
open Filter MeasureTheory ActualFiniteSU2OverlapU01 ActualU1PolaritySpectralU01
open ActualD01CollarEnergyExtension ActualD01JointBorelMask
variable {n:ℕ} [NeZero n]
def thresholdSeq (m:ℕ):PositiveThreshold:=⟨1/(m+1:ℝ),by change 0<1/(m+1:ℝ); positivity⟩
theorem threshold_seq_zero : Tendsto (fun m=>(thresholdSeq m).val) atTop (nhds 0) := by
  simpa [thresholdSeq,Nat.cast_add,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
def positiveMaskExtension (U:Config n):Op n:=extensionMask U (fun lam=>decide (0<lam))
theorem positive_mask_limit (U:Config n):
    Tendsto (fun m=>extensionMask U (fun lam=>decide ((thresholdSeq m).val<lam)))
      atTop (nhds (positiveMaskExtension U)) := by
  let A:=energyExtension U
  let hA:=energy_extension_psd U
  let V:=hA.1.eigenvectorUnitary.val
  let d:=hA.1.eigenvalues
  have he:Tendsto (fun m i=>if (thresholdSeq m).val<d i then (1:ℝ) else 0) atTop
      (nhds (fun i=>if 0<d i then (1:ℝ) else 0)):=by
    apply tendsto_pi_nhds.2
    intro i
    by_cases hi:0<d i
    · rw [if_pos hi]
      have hlt:∀ᶠ m in atTop,(thresholdSeq m).val<d i:=threshold_seq_zero.eventually (gt_mem_nhds hi)
      exact tendsto_const_nhds.congr' (hlt.mono fun m hm=>by simp [hm])
    · rw [if_neg hi]
      have hn:∀ m,¬(thresholdSeq m).val<d i:=fun m=>not_lt_of_ge ((le_of_not_gt hi).trans (thresholdSeq m).property.le)
      simp [hn]
  have hf:(fun m=>extensionMask U (fun lam=>decide ((thresholdSeq m).val<lam)))=
      (fun m=>spec V (fun i=>if (thresholdSeq m).val<d i then 1 else 0)):=by
    funext m
    unfold extensionMask psdMask
    apply congrArg (spec V)
    funext i
    by_cases hi:(thresholdSeq m).val<d i <;> simp [d,hi]
  have hmask:positiveMaskExtension U=spec V (fun i=>if 0<d i then 1 else 0):=by
    unfold positiveMaskExtension extensionMask psdMask
    apply congrArg (spec V)
    funext i
    by_cases hi:0<d i <;> simp [d,hi]
  rw [hf,hmask]
  exact (specLinear V).continuous_of_finiteDimensional.continuousAt.tendsto.comp he
/-- Zero threshold is handled separately, not by an undefined rational inverse H^m. -/
theorem positive_mask_borel : Measurable (positiveMaskExtension (n:=n)) := by
  apply measurable_of_tendsto_metrizable
  · intro m
    exact strict_high_joint_borel.comp (measurable_id.prodMk (measurable_const (a:=thresholdSeq m)))
  · exact tendsto_pi_nhds.2 positive_mask_limit
theorem zero_mask_eq_complement (U:Config n):
    extensionMask U (fun lam=>decide (lam=0))=1-positiveMaskExtension U := by
  let V:=(energy_extension_psd U).1.eigenvectorUnitary.val
  unfold positiveMaskExtension extensionMask psdMask
  rw [←spec_one V (energy_extension_psd U).1.eigenvectorUnitary.property.2,←spec_sub]
  apply congrArg (spec V)
  funext i
  have hn:0≤(energy_extension_psd U).1.eigenvalues i:=(energy_extension_psd U).eigenvalues_nonneg i
  by_cases hp:0<(energy_extension_psd U).1.eigenvalues i
  · simp [hp,ne_of_gt hp,Pi.sub_apply]
  · have hz:(energy_extension_psd U).1.eigenvalues i=0:=le_antisymm (le_of_not_gt hp) hn
    simp [hz,Pi.sub_apply]
theorem zero_mask_borel : Measurable (fun U:Config n=>extensionMask U (fun lam=>decide (lam=0))) := by
  have he:(fun U:Config n=>extensionMask U (fun lam=>decide (lam=0)))=(fun U=>1-positiveMaskExtension U):=funext zero_mask_eq_complement
  rw [he]
  exact measurable_const.sub positive_mask_borel
theorem positive_low_eq_difference (U:Config n) (t:PositiveThreshold):
    extensionMask U (fun lam=>decide (0<lam∧lam≤t.val))=
      positiveMaskExtension U-extensionMask U (fun lam=>decide (t.val<lam)) := by
  let V:=(energy_extension_psd U).1.eigenvectorUnitary.val
  unfold positiveMaskExtension extensionMask psdMask
  rw [←spec_sub]
  apply congrArg (spec V)
  funext i
  let lam:=(energy_extension_psd U).1.eigenvalues i
  change (if decide (0<lam∧lam≤t.val) then (1:ℝ) else 0)=
    (if decide (0<lam) then (1:ℝ) else 0)-(if decide (t.val<lam) then (1:ℝ) else 0)
  by_cases hp:0<lam
  · by_cases hh:t.val<lam
    · simp [hp,hh,not_le_of_gt hh]
    · simp [hp,hh,le_of_not_gt hh]
  · have hn:¬t.val<lam:=not_lt_of_ge ((le_of_not_gt hp).trans t.property.le)
    simp [hp,hn]
theorem positive_low_joint_borel :
    Measurable (fun x:Config n×PositiveThreshold=>extensionMask x.1 (fun lam=>decide (0<lam∧lam≤x.2.val))) := by
  have he:(fun x:Config n×PositiveThreshold=>extensionMask x.1 (fun lam=>decide (0<lam∧lam≤x.2.val)))=
      fun x=>positiveMaskExtension x.1-extensionMask x.1 (fun lam=>decide (x.2.val<lam)):=by
    funext x
    exact positive_low_eq_difference x.1 x.2
  rw [he]
  exact (positive_mask_borel.comp measurable_fst).sub strict_high_joint_borel
#print axioms threshold_seq_zero
#print axioms positive_mask_limit
#print axioms positive_mask_borel
#print axioms zero_mask_eq_complement
#print axioms zero_mask_borel
#print axioms positive_low_eq_difference
#print axioms positive_low_joint_borel
end
end XuGap.ActualD01PositiveBorelMask
