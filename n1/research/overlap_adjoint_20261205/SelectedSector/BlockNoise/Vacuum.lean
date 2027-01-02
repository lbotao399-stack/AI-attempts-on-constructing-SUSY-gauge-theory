import BlockNoise.Iterate

/-! Transport the actual U02 vacuum on the original links, including the endpoint of zero mass. Division is done only after the vacuum has been integrated. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
open WeightedTree (partition signed)
variable [NeZero n] (t : Transition P) (β μ : ℝ) (g : 2 ≤ n) (e : Even n)
    (h : 0 ≤ μ) (hm : μ ≤ 1)

def vacuum (U : Config n) := (partition β μ U).re

theorem vacuum_int : Integrable (vacuum β μ) (linkMeasure n) :=
  Complex.reCLM.integrable_comp (BareBound.vacuum_integrable β μ)

theorem vacuum_total :
    (∫ U, vacuum β μ U ∂linkMeasure n) = (denominator (n:=n) β μ).re :=
  Complex.reCLM.integral_comp_comm (BareBound.vacuum_integrable β μ)

include t g e h hm in
theorem vacuum_pos (V : Config m) : 0 < push P (vacuum β μ) V := by
  refine strict P t _ (vacuum_int β μ) (fun U => BareBound.vacuum_nonneg β μ U g e h hm) ?_ V
  rw [vacuum_total]
  exact BareBound.denominator_pos β μ g e h hm

include t in
theorem vacuum_preserved :
    Complex.ofReal (∫ V, push P (vacuum β μ) V ∂linkMeasure m) = denominator (n:=n) β μ := by
  rw [preserve P t _ (vacuum_int β μ),vacuum_total,BareBound.denominator_cast]

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.vacuum
#print axioms XuGap.BlockNoise.vacuum_int
#print axioms XuGap.BlockNoise.vacuum_total
#print axioms XuGap.BlockNoise.vacuum_pos
#print axioms XuGap.BlockNoise.vacuum_preserved
