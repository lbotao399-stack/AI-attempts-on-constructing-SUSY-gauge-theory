import XuGap.BorelTuple

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Complementary selections with one common density

The complement acts on the entire tuple. Off the support of the
Wilson factor the reading is identically zero, even on an empty grid.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (W : Family r) (m : TupleMark r)
    (xs l : List (SourceRow r)) (U : r.gaugeConfig)

def tupleCap (m : TupleMark r) (H : ℝ) : Prop := 0 ≤ H ∧ ∀ U t, ‖m U t‖ ≤ H

theorem tupleCap.complement {r : XuGap.ActualU1FiniteRegulator} {m : TupleMark r}
    {H : ℝ} (h : tupleCap r m H) : tupleCap r (1-m) (1+H) := by
  refine ⟨add_nonneg zero_le_one h.1,fun U t => ?_⟩
  exact (norm_sub_le (1 : ℂ) (m U t)).trans (add_le_add norm_one.le (h.2 U t))

theorem tuple_scale_bound {H : ℝ} (h : tupleCap r m H) :
    ‖markedTuple r W m xs l U‖ ≤ H * multiVariation r W xs l U :=
  tuple_bound _ _ _ _ _ (h.2 U)

theorem tuple_add_mark (p : TupleMark r) :
    markedTuple r W (m+p) xs l U = markedTuple r W m xs l U + markedTuple r W p xs l U :=
  tuple_add _ _ _ _ _ _ _

theorem tuple_one_mark :
    markedTuple r W 1 xs l U =
      weighted r W U (letters (materialize xs U ++ materialize l U)) := by
  by_cases a : gaugeDensity r.beta U = 0
  · have b := tuple_scale_bound r W 1 xs l U (H := 1)
      ⟨zero_le_one, fun _ _ => (norm_one (α := ℂ)).le⟩
    rw [multi_zero r _ _ _ a,mul_zero] at b
    rw [norm_eq_zero.mp (le_antisymm b (norm_nonneg _)),weighted_apply,scalarWeight,a,Complex.ofReal_zero,zero_div,zero_mul]
  exact tuple_unit (heights_resolve r a) _ _ _

theorem tuple_restore :
    markedTuple r W m xs l U + markedTuple r W (1-m) xs l U =
      weighted r W U (letters (materialize xs U ++ materialize l U)) := by
  rw [← tuple_add_mark,add_sub_cancel,tuple_one_mark]

#print axioms XuGap.OriginalMeasure.Occupied.tupleCap.complement
#print axioms XuGap.OriginalMeasure.Occupied.tuple_scale_bound
#print axioms XuGap.OriginalMeasure.Occupied.tuple_add_mark
#print axioms XuGap.OriginalMeasure.Occupied.tuple_one_mark
#print axioms XuGap.OriginalMeasure.Occupied.tuple_restore

end XuGap.OriginalMeasure.Occupied
