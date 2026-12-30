import XuGap.WardContactAction
import XuGap.ActualFilledCenteredSeparated948

/-!
# The full native contact recurrence equals the measured packet

Every contraction consumes the two actual occurrences, keeping
the original order of all surviving positions.
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualFilledCenteredNative948 XuGap.ActualFilledCenteredSeparated948
namespace XuGap.WardContact

variable {n : ℕ}

theorem acting_one : acting n 1 = 1 := by
  change action n 1 1 = _
  rw [map_one (action n)]
  rfl

theorem acting_cons (u : NativeRow n) (x : Obs n) :
    acting n (row u * x) = insert n u (acting n x) := by
  change action n (LatticeGap.row u * x) 1 = _
  rw [map_mul,Module.End.mul_apply,action_row]
  rfl

variable [NeZero n]

theorem native_packet (l : List (NativeRow n)) :
    acting n (centered l) = packet (insert n) fineContact l 1 := by
  induction l using (measure (@List.length (NativeRow n))).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [centered_empty,acting_one,packet_empty]
    | cons u l =>
      rw [centered_cons,map_add,acting_cons,packet_cons,mark_positions,map_sum,
        ih l (Nat.lt_succ_self l.length)]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, ih (l.eraseIdx j.val)
        (lt_of_le_of_lt (List.length_eraseIdx_le l j.val) (Nat.lt_succ_self l.length))]

theorem separated_packet (ws : List (List (NativeRow n))) (h : ws.Pairwise siteSeparated) :
    acting n (ws.map centered).prod = packet (insert n) fineContact ws.flatten 1 := by
  rw [← centered_flatten_siteSeparated ws h,native_packet]

#print axioms XuGap.WardContact.acting_one
#print axioms XuGap.WardContact.acting_cons
#print axioms XuGap.WardContact.native_packet
#print axioms XuGap.WardContact.separated_packet

end XuGap.WardContact
