import PositiveExcess

/-!
# Local positive remainders control the signed loss for every terminal event
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory}

variable (z : HistoryBonds t) (p : PatchTest (t.side t.depth)) (f : StepDensities t)

def HistoryBonds.excess (z : HistoryBonds t) (f : StepDensities t) (i : ℕ) :=
  if h : i < t.depth then
    ∫ V, max (f.value (i+1) h V - (z.bond i h).out (f.value i h.le) V) 0 ∂linkMeasure (t.side (i+1))
  else 0

theorem HistoryBonds.loss_le :
    z.loss p f ≤ ∑ i ∈ Finset.range t.depth, z.excess f i := by
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [HistoryBonds.excess,dif_pos h,HistoryBonds.defect,dif_pos h]
  exact PatchTest.excess_le _ ((f.int _ _).sub (out_integrable _ (f.meas _ _) (f.int _ _)))

theorem HistoryBonds.excess_formula (i : ℕ) (h : i < t.depth) :
    z.excess f i =
      ((∫ V, |f.value (i+1) h V - (z.bond i h).out (f.value i h.le) V| ∂linkMeasure (t.side (i+1))) +
        ((∫ V, f.value (i+1) h V ∂linkMeasure (t.side (i+1))) -
         (∫ U, f.value i h.le U ∂linkMeasure (t.side i)))) / 2 := by
  have q := out_integrable (z.bond i h) (f.meas i h.le) (f.int _ _)
  have w := excess_mass ((f.int (i+1) h).sub q)
  simp only [Pi.sub_apply] at w
  rw [HistoryBonds.excess,dif_pos h,w,integral_sub (f.int _ _) q,out_mass _ (f.meas _ _) (f.int _ _)]

def StepDensities.divide (f : StepDensities t) (Z : ℕ → ℝ) : StepDensities t where
  value i h U := f.value i h U / Z i
  meas i h := (f.meas i h).div_const _
  int i h := (f.int i h).div_const _

theorem StepDensities.last_divide (Z : ℕ → ℝ) (side : t.side t.depth = m) (V : Config m) :
    (f.divide Z).lastValue side V = f.lastValue side V / Z t.depth := by
  subst m
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.loss_le
#print axioms XuGap.MagneticGrid.HistoryBonds.excess_formula
#print axioms XuGap.MagneticGrid.StepDensities.last_divide
