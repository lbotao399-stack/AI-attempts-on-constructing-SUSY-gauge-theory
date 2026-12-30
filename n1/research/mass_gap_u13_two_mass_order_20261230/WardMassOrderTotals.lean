import XuGap.WardMassOrderAffinity
import XuGap.WardMassOrderIndex
import XuGap.WardMassOrderYoung

/-!
# Integrals with respect to the original link probability
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def partition (v : ℝ) := total r.geometry.n r.beta (Real.sqrt v)
def endpoint (v h : ℝ) := partition r (step v h)
def pairTotal (v h : ℝ) := endpoint r v (-h) * endpoint r v h
def compensated (v h : ℝ) :=
  ∫ U, adjusted r.beta v h U ∂linkMeasure r.geometry.n
def common (v h : ℝ) :=
  ∫ U, bridge r.beta v h U ∂linkMeasure r.geometry.n

theorem part_eq (v : ℝ) :
    partition r v = ∫ U, weight r.beta v U ∂linkMeasure r.geometry.n := rfl

theorem part_pos (hv : 0 < v) : 0 < partition r v :=
  total_pos _ _ r.geometry.even (Real.sqrt_pos.mpr hv)

theorem end_pos (hs : small v h) : 0 < endpoint r v h :=
  part_pos r (step_range hs).1

theorem pair_pos (hs : small v h) : 0 < pairTotal r v h :=
  mul_pos (end_pos r (small_neg hs)) (end_pos r hs)

theorem on_links {g : r.gaugeConfig → ℝ} (hg : Continuous g) :
    Integrable g (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weight_int (v : ℝ) : Integrable (weight r.beta v) (linkMeasure r.geometry.n) :=
  on_links r (weight_cont _ _ r.geometry.even)

theorem adj_int (hs : small v h) :
    Integrable (adjusted r.beta v h) (linkMeasure r.geometry.n) :=
  on_links r (adjusted_cont _ r.geometry.even hs)

theorem comp_nn (hs : small v h) : 0 ≤ compensated r v h :=
  integral_nonneg fun U => adjusted_nn _ U r.geometry.even hs

theorem common_nn (v h : ℝ) : 0 ≤ common r v h :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

#print axioms XuGap.WardMassOrder.partition
#print axioms XuGap.WardMassOrder.endpoint
#print axioms XuGap.WardMassOrder.pairTotal
#print axioms XuGap.WardMassOrder.compensated
#print axioms XuGap.WardMassOrder.common
#print axioms XuGap.WardMassOrder.part_eq
#print axioms XuGap.WardMassOrder.part_pos
#print axioms XuGap.WardMassOrder.end_pos
#print axioms XuGap.WardMassOrder.pair_pos
#print axioms XuGap.WardMassOrder.on_links
#print axioms XuGap.WardMassOrder.weight_int
#print axioms XuGap.WardMassOrder.adj_int
#print axioms XuGap.WardMassOrder.comp_nn
#print axioms XuGap.WardMassOrder.common_nn

end XuGap.WardMassOrder
