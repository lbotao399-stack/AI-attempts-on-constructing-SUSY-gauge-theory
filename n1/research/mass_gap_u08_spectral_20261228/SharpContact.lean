import XuGap.CenteredVariation
import XuGap.ContactRecursion
import XuGap.HeightChirality

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Raw and centered two-row functions with the exact spectral contact

The same formula holds on every stratum, including s = 0. At positive
height the centered term can additionally be expressed by the line
kernel. At zero its undivided value is retained.
-/

variable {n : ℕ} [NeZero n]

theorem contact_pair_action (u v : Test (Slot n)) :
    sourceAction (contact n) (letters [u,v]) =
      letters [u,v] + (((u ᵥ* (-charge)) ⬝ᵥ v) • (1 : Bra (Slot n))) := by
  have t : letters ([] : List (Test (Slot n))) = 1 := rfl
  rw [letters_cons,letters_cons,t,mul_one,contact_shear.prepend]
  have s : sourceAction (contact n) (gen v) = gen v := by
    simpa only [contact_shear.empty,leftErase_empty,map_zero,sub_zero,mul_one] using
      contact_shear.prepend v 1
  have e : leftErase (u ᵥ* charge) (gen v) = ((u ᵥ* charge) ⬝ᵥ v) • (1 : Bra (Slot n)) := by
    simpa only [mul_one,leftErase_empty,mul_zero,sub_zero] using leftErase_step (u ᵥ* charge) v 1
  rw [s,e,map_smul,contact_shear.empty,Matrix.vecMul_neg,neg_dotProduct,neg_smul,
    ← sub_eq_add_neg]

theorem bare_two_height (U : Config n) (s : ℝ) (x y : Test (Slot n)) :
    bareSource U (letters [x ᵥ* atom U s,y]) =
      centeredSource U (letters [x ᵥ* atom U s,y]) +
        contactAt U s x y * vacuum U masslessTuning := by
  rw [← contact_restore,times,LinearMap.comp_apply,contact_pair_action,map_add,map_smul,
    centered_vacuum,smul_eq_mul,contactAt,contactAtom,Matrix.vecMul_vecMul]

theorem centered_two_height {U : Config n} {β s : ℝ} (ha : gaugeDensity β U ≠ 0)
    (h : 0 < s) (x y : Test (Slot n)) :
    centeredSource U (letters [x ᵥ* atom U s,y]) = lineAt U s x y * vacuum U masslessTuning := by
  have t := height_isolate ha h x y []
  simp only [List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,add_zero,sourceWordAt] at t
  change lineAt U s x y * centeredSource U 1 = _ at t
  rw [centered_vacuum] at t
  exact t.symm

variable (r : XuGap.ActualU1FiniteRegulator)

theorem weighted_empty (U : r.gaugeConfig) :
    scalarWeight r U * vacuum U masslessTuning = (normalizedWeight r U : ℂ) := by
  rw [← pair_empty,pair_weight_real,weighted_apply,pairedBra,original_empty]

theorem original_contact (x : SourceRow r) (y : Test r.slots) (U : r.gaugeConfig) (s : ℝ) :
    readingAt r bareSource x [y] U s = readingAt r centeredSource x [y] U s +
      contactAt U s (x U) y * (normalizedWeight r U : ℂ) := by
  rw [readingAt,readingAt,weighted_apply,weighted_apply,bare_two_height,mul_add,
    ← weighted_empty,mul_left_comm (scalarWeight r U) (contactAt _ _ _ _)]

theorem positive_reading (x : SourceRow r) (y : Test r.slots) (U : r.gaugeConfig)
    {s : ℝ} (h : 0 < s) :
    readingAt r centeredSource x [y] U s =
      lineAt U s (x U) y * (normalizedWeight r U : ℂ) := by
  rw [readingAt,weighted_apply,← weighted_empty]
  by_cases a : gaugeDensity r.beta U = 0
  · simp [scalarWeight,a]
  rw [centered_two_height a h,mul_left_comm]

#print axioms XuGap.OriginalMeasure.Occupied.contact_pair_action
#print axioms XuGap.OriginalMeasure.Occupied.bare_two_height
#print axioms XuGap.OriginalMeasure.Occupied.centered_two_height
#print axioms XuGap.OriginalMeasure.Occupied.weighted_empty
#print axioms XuGap.OriginalMeasure.Occupied.original_contact
#print axioms XuGap.OriginalMeasure.Occupied.positive_reading

end XuGap.OriginalMeasure.Occupied
