import XuGap.SeaPositive
import XuGap.WardSeaWick
import XuGap.SeaLaw
import XuGap.WholePairs

/-!
# Paid chiral pair as an original undivided exterior coefficient

The original centered pair includes the physical factor 1-m. Its
contact is canceled before taking the norm. Keep the vacuum on the
left of every conditional reading.
-/

noncomputable section
open scoped Matrix
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (u v : Test (Slot n))

include ha hm

theorem uncut_split :
    uncut U m u v + (u ᵥ* charge) ⬝ᵥ v =
      (1-(m:ℂ)) * bilinear (green U m) u v := by
  rw [uncut,inverseRow,← Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec,
    inverse_contact U ha hm,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec_assoc,dotProduct_add,dotProduct_smul,smul_eq_mul,
    Matrix.dotProduct_mulVec,Matrix.vecMul_neg,neg_dotProduct,bilinear,dualRow,
    Matrix.dotProduct_mulVec]
  abel

theorem centered_two :
    fieldKet U m (centered charge u (centered charge v 1)) =
      vacuum U m * ((1-(m:ℂ)) * bilinear (green U m) u v) := by
  rw [← uncut_split U ha hm,centered_apply,centered_apply,remove_empty,add_zero,
    map_add,inverseRow_read U ha hm,remove_raw,remove_raw,remove_empty,remove_empty,
    map_zero,sub_zero,sub_zero,map_smul,map_smul,field_empty,uncut,smul_eq_mul,smul_eq_mul]
  ring

theorem original_paid (l : Line n) :
    fieldKet U m (pairedBra [l]) =
      vacuum U m * ((1-(m:ℂ)) * (compulsory U l m : ℂ)) := by
  rw [pairedBra_cons,pairedBra,Line.put_apply,centered_anti charge_transpose,
    map_smul,map_neg,centered_two U ha hm,smul_eq_mul,← paid_pair U ha hm l]
  ring

omit ha in
theorem original_paid_integral (β : ℝ) (e : Even n) (l : Config n → Line n) :
    (∫ U, (gaugeDensity β U : ℂ) * fieldKet U m (pairedBra [l U]) ∂linkMeasure n) /
        denominator (n := n) β m =
      (1-(m:ℂ)) * Complex.ofReal (∫ U, compulsory U (l U) m ∂probability n β m) := by
  rw [← integral_complex_ofReal,← integral_const_mul]
  exact source_average β m e hm _ _ fun U h => original_paid U h hm (l U)

#print axioms XuGap.Measured.Sea.uncut_split
#print axioms XuGap.Measured.Sea.centered_two
#print axioms XuGap.Measured.Sea.original_paid
#print axioms XuGap.Measured.Sea.original_paid_integral

end XuGap.Measured.Sea
