import Weight

/-!
# Restriction agrees with weighting by a measurable indicator
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


variable [NormedSpace ℂ V]

theorem weight_indicator {m : VectorMeasure W V} {b : ℝ} (hm : VariationBound m b)
    {D : Set W} (hd : MeasurableSet D) :
    HasWeight m (D.indicator (fun _ => (1:ℂ))) (m.restrict D) b := by
  classical
  let s := SimpleFunc.piecewise D hd (SimpleFunc.const W (1:ℂ)) (SimpleFunc.const W 0)
  have eval (w : W) : s w = if w ∈ D then 1 else 0 := by
    simp [s,SimpleFunc.piecewise_apply]
  have func : ⇑s = D.indicator (fun _ => (1:ℂ)) := by
    funext w
    rw [eval,Set.indicator]
  have eq : simpleAction m s = m.restrict D := by
    ext E he
    rw [simpleAction_apply m s he,m.restrict_apply hd he]
    have fibre : s ⁻¹' {(1:ℂ)} = D := by
      ext w
      by_cases h : w ∈ D <;> simp [eval,h]
    rw [Finset.sum_eq_single (1:ℂ),fibre,one_smul]
    · intro z hz hn
      obtain ⟨w,rfl⟩ := SimpleFunc.mem_range.mp hz
      have hw : w ∉ D := fun hw => hn (by simp [eval,hw])
      simp [eval,hw]
    intro h
    have e : D = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,hw⟩
      exact h (SimpleFunc.mem_range.mpr ⟨w,by simp [eval,hw]⟩)
    rw [fibre,e,Set.inter_empty,m.empty,smul_zero]
  rw [← func,← eq]
  exact HasWeight.simple hm s

#print axioms E07.Review.weight_indicator
end E07.Review
