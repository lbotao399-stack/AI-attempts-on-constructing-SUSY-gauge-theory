import XuGap.WindowStage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Measurable signed words and marked variations

The positions in a word may have identical labels. The recursion erases
one occurrence at a time. A product of absolute sums is used only for
the marked legs beside an intact complementary coefficient.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {Ω I H : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem pairs_meas (a : Ω → I → I → ℂ)
    (ha : ∀ i j, AEMeasurable (fun z => a z i j) μ) (l : List I) :
    AEMeasurable (fun z => pairs (a z) l) μ := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp only [pairs_empty]; exact aemeasurable_const
    | cons i l =>
      simp only [pairs_expand]
      apply Finset.aemeasurable_sum
      intro j _
      apply (aemeasurable_const.mul (ha i (l.get j))).mul
      exact ih (l.eraseIdx j.val) (show (l.eraseIdx j.val).length < (i :: l).length by
        simp only [List.length_cons,List.length_eraseIdx,if_pos j.isLt]; omega)

def scalarReading (a : I → I → ℂ) : Reading I ℂ ℂ where
  T _ := 0
  b := a
  x := 1
  ω := LinearMap.id

theorem full_pairs (a : I → I → ℂ) (l : List I) :
    (scalarReading a).full l = pairs a l := rfl

theorem low_pairs (a : I → I → ℂ) (S : Display I H ℂ) (l : List I) :
    (scalarReading a).low S l =
      pairs (fun i j => a i j - line S.grid (S.w i j) (S.actual i j)) l := rfl

def leg (S : Display I H ℂ) (i j : I) :=
  ∑ c ∈ S.grid, ‖S.w i j c * S.actual i j c‖

theorem heights_product (S : Display I H ℂ) {r : ℕ} (p : Fin r → I × I) (u : ℂ) :
    heights S p u = (∏ j, leg S (p j).1 (p j).2) * ‖u‖ := by
  simp only [heights,mass,norm_mul (tensor _ _) u,← Finset.sum_mul,tensor_norm]
  rfl

theorem heights_meas (S : Ω → Display I H ℂ) {r : ℕ} (p : Fin r → I × I)
    (u : Ω → ℂ) (hs : ∀ i j, AEMeasurable (fun z => leg (S z) i j) μ)
    (hu : AEMeasurable u μ) :
    AEMeasurable (fun z => heights (S z) p (u z)) μ := by
  simp only [heights_product]
  exact (Finset.aemeasurable_prod _ fun j _ => hs (p j).1 (p j).2).mul hu.norm

#print axioms XuGap.Measured.Sea.pairs_meas
#print axioms XuGap.Measured.Sea.scalarReading
#print axioms XuGap.Measured.Sea.full_pairs
#print axioms XuGap.Measured.Sea.low_pairs
#print axioms XuGap.Measured.Sea.leg
#print axioms XuGap.Measured.Sea.heights_product
#print axioms XuGap.Measured.Sea.heights_meas

end XuGap.Measured.Sea
