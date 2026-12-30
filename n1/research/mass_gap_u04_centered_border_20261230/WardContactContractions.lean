import XuGap.WardContactRead
import XuGap.WardContactRules
import XuGap.WardContactPacket

/-!
# A Wick recurrence with the true gauge-dependent local correction
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.Measured XuGap.Measured.Window XuGap.ActualFilledCenteredNative948
namespace XuGap.WardContact

variable {n : ℕ}

def deletion (B : Op n) (u : NativeRow n) : Acting (Slot n) :=
  Complex.I • remove (u ᵥ* B)

theorem cross (B : Op n) (h : Bᵀ = -B) (u v : NativeRow n) (x : Bra (Slot n)) :
    deletion B u (insert n v x) = cov B u v • x - insert n v (deletion B u x) := by
  simp only [insert,deletion,LinearMap.smul_apply,map_smul,smul_smul,Complex.I_mul_I,
    neg_smul,one_smul,remove_raw,cov_eq B h]
  abel

variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem physical_rules (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    Contractions (insert n) (deletion (majoranaMatrix U m)⁻¹)
      (cov (majoranaMatrix U m)⁻¹) (fieldKet U m) 1 where
  read u x := by
    simp only [insert,deletion,LinearMap.smul_apply,map_smul]
    rw [read_inverse U m β ha (actual_unit β U m e ha hm)]
  cross := cross _ (inverse_skew _ (actual_unit β U m e ha hm) (actual_skew β U m ha))
  stop u := by simp only [deletion,LinearMap.smul_apply,remove_empty,smul_zero]

theorem positive_read (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
    (l : List (NativeRow n)) :
    LatticeGap.berezin U m (ActualFilledCenteredNative948.centered l) =
      vacuum U m * pairs (cov ((majoranaMatrix U m)⁻¹ + charge)) l := by
  rw [berezin_action,LinearMap.comp_apply,native_packet,
    (physical_rules β U m e ha hm).full,field_empty]
  have he : (fun i j => cov (majoranaMatrix U m)⁻¹ i j + fineContact i j) =
      cov ((majoranaMatrix U m)⁻¹ + charge) := by
    funext i j
    rw [cov_sum,fine_eq]
  rw [he]

#print axioms XuGap.WardContact.deletion
#print axioms XuGap.WardContact.cross
#print axioms XuGap.WardContact.physical_rules
#print axioms XuGap.WardContact.positive_read

end XuGap.WardContact
