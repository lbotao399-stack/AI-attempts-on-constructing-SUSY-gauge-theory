import BareBound.Original

/-! Row conditions for the physical massless regulator. The clover readings use all four leaves. The equation bound holds even away from the admitted set. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 MeasureTheory
variable {n : ℕ} [NeZero n] (a m : ℝ) (f : Slot n → ℂ)

theorem equation_bound (A : Config n) (i : Slot n) :
    ‖equationRow a m A f i‖ ≤
      ‖a * Real.sqrt a‖ * (∑ j, ‖f j‖ * max 1 |m|) := by
  rw [equationRow,norm_mul,Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine norm_sum_le_of_le _ (fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((coordinate _ j i).trans (dirac m A)) (norm_nonneg _)

theorem equation_measurable (i : Slot n) :
    Measurable (fun A : Config n => equationRow a m A f i) := by
  refine measurable_const.mul (Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul ?_))
  letI : MeasurableSpace (Op n) := borel _
  letI : BorelSpace (Op n) := ⟨rfl⟩
  have a' : Continuous (fun M : Op n => M j i) :=
    continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) j i
  exact a'.measurable.comp (WeightedTree.massive_measurable m)

def BoundedRow (w : Config n → Slot n → ℂ) : Prop :=
  (∀ i, Measurable (fun A => w A i)) ∧ ∃ C : ℝ, ∀ A i, ‖w A i‖ ≤ C

omit [NeZero n] in
theorem compact {w : Config n → Slot n → ℂ} (h : Continuous w) : BoundedRow w := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨fun i => ((continuous_apply i).comp h).measurable,C,
    fun A i => (norm_le_pi_norm (w A) i).trans (hC A (Set.mem_univ _))⟩

theorem current (x : Site n) (μ α : Fin 4) :
    BoundedRow (fun A => supercurrentRow A x μ α) :=
  compact (actual_supercurrentRow_continuous x μ α)

theorem trace (x : Site n) (α : Fin 4) :
    BoundedRow (fun A => curvatureTraceRow A x α) :=
  compact (actual_curvatureTraceRow_continuous x α)

omit [NeZero n] in
theorem smear : BoundedRow (fun _ => smearedGluinoRow a f) :=
  compact continuous_const

theorem equation : BoundedRow (fun A => equationRow a m A f) :=
  ⟨equation_measurable a m f,_,equation_bound a m f⟩

end
end XuGap.BareBound
#print axioms XuGap.BareBound.equation_bound
#print axioms XuGap.BareBound.equation_measurable
#print axioms XuGap.BareBound.BoundedRow
#print axioms XuGap.BareBound.compact
#print axioms XuGap.BareBound.current
#print axioms XuGap.BareBound.trace
#print axioms XuGap.BareBound.smear
#print axioms XuGap.BareBound.equation
