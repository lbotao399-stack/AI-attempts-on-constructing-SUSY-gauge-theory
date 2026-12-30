import XuGap.WardMatrix
import XuGap.WardFront

/-!
# Right exterior order and the literal left-source coefficient

Every reversal comes from moving one generator through the already
inserted word. In particular no even-degree assumption is needed.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

theorem reversal_power (k : ℕ) : reversal ℂ k = (-1:ℂ)^(k*(k-1)/2) := by
  induction k with
  | zero => simp [reversal]
  | succ k ih =>
    rw [reversal,ih,← pow_add]
    congr 1
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one]
      have e : (j+1+1)*(j+1) = 2*(j+1) + (j+1)*j := by ring
      rw [e]
      omega

variable {I : Type}

theorem move_last (u : Test I) (l : List (Test I)) :
    (l.map gen).prod * gen u =
      ((-1:ℂ)^l.length) • (gen u * (l.map gen).prod) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,ih,Algebra.mul_smul_comm,front_anti,
      List.length_cons,pow_succ,mul_neg_one,neg_smul,smul_neg]

theorem right_order (l : List (Test I)) :
    packet raw (fun _ _ => (0:ℂ)) l 1 =
      reversal ℂ l.length • (l.map gen).prod := by
  induction l with
  | nil => simp [packet_empty,reversal]
  | cons u l ih =>
    rw [packet_cons,ih,mark_positions]
    simp only [mul_zero,zero_smul,Finset.sum_const_zero,add_zero]
    rw [raw_apply,Algebra.smul_mul_assoc,move_last,smul_smul,List.length_cons,
      List.map_cons,List.prod_cons,reversal,mul_comm (reversal ℂ _)]

theorem right_blade {k : ℕ} (f : Fin k → Test I) :
    packet raw (fun _ _ => (0:ℂ)) (List.ofFn f) 1 =
      (-1:ℂ)^(k*(k-1)/2) • blade f := by
  rw [right_order,List.length_ofFn,reversal_power,List.map_ofFn,blade,ExteriorAlgebra.ιMulti_apply]
  rfl

variable {n : ℕ} [NeZero n]

theorem original_order (U : Config n) (m : ℝ) (k : ℕ) (f : Fin k → Test (Slot n)) :
    fieldKet U m (packet raw (fun _ _ => (0:ℂ)) (List.ofFn f) 1) =
      leftSourceCoefficient U m k f := by
  rw [right_blade,map_smul,field_read,smul_eq_mul,leftSourceCoefficient]

#print axioms XuGap.Measured.Sea.reversal_power
#print axioms XuGap.Measured.Sea.move_last
#print axioms XuGap.Measured.Sea.right_order
#print axioms XuGap.Measured.Sea.right_blade
#print axioms XuGap.Measured.Sea.original_order

end XuGap.Measured.Sea
