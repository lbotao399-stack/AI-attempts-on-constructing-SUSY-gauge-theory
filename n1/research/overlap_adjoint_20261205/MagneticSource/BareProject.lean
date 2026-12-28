import BareDegree

/-!
# Only the column pairings with the bra enter the overlap
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

theorem slide_to_front (v : Fields n) (l r : List (Fields n)) :
    filled (l++v::r) = ((-1:ℂ)^l.length) • insertField v (filled (l++r)) := by
  induction l with
  | nil => simp [filled]
  | cons u l ih =>
    rw [List.cons_append,List.cons_append,filled,filled,ih,map_smul,
      eq_neg_of_add_eq_zero_left (insert_car u v _),List.length_cons,pow_succ,
      mul_smul,neg_one_smul]

theorem slide_empty (b : List (Fields n)) (v : Fields n) (h : ∀ u ∈ b, ⟪u,v⟫_ℂ = 0)
    (l r : List (Fields n)) : ⟪filled b,filled (l++v::r)⟫_ℂ = 0 := by
  have e := filled_erase b v (fun u hu => inner_eq_zero_symm.mp (h u hu))
  rw [slide_to_front,inner_smul_right,←erase_adjoint,e,inner_zero_left,mul_zero]

theorem keep_pairings (b : List (Fields n)) (R : Fields n → Fields n)
    (h : ∀ u ∈ b, ∀ v, ⟪u,v⟫_ℂ = ⟪u,R v⟫_ℂ) (l r : List (Fields n)) :
    ⟪filled b,filled (l++r)⟫_ℂ = ⟪filled b,filled (l++r.map R)⟫_ℂ := by
  induction r generalizing l with
  | nil => rfl
  | cons v r ih =>
    have e := slide_empty b (v-R v) (fun u hu => by
      rw [inner_sub_right,h u hu v,sub_self]) l r
    rw [sub_eq_add_neg,filled_add,inner_add_right,←neg_one_smul ℂ (R v),
      filled_scale,inner_smul_right,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at e
    rw [List.map_cons,e]
    simpa only [List.append_assoc,List.singleton_append] using ih (l++[R v])

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slide_to_front
#print axioms XuGap.MagneticGrid.slide_empty
#print axioms XuGap.MagneticGrid.keep_pairings
