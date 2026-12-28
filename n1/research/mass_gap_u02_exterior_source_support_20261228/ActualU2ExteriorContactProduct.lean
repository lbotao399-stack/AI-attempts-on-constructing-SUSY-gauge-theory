import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Complex.Basic
namespace XuGap.ActualU2ExteriorContactProduct
noncomputable section
open ExteriorAlgebra
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
local notation "E" => ExteriorAlgebra ℂ V
def pairTerm (c:ℂ) (u v:V) : E := c • (ι ℂ u*ι ℂ v)
theorem pairTerm_square (c:ℂ) (u v:V) : pairTerm c u v*pairTerm c u v=0 := by
  have h : ι ℂ v*ι ℂ u= -(ι ℂ u*ι ℂ v) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  unfold pairTerm
  rw [smul_mul_assoc,mul_smul_comm]
  -- move adjacent odd generators together
  calc
    _ = c • c • (ι ℂ u * (ι ℂ v*ι ℂ u) * ι ℂ v) := by simp [mul_assoc]
    _ = _ := by
      rw [h]
      have hh : ι ℂ u * (-(ι ℂ u*ι ℂ v)) * ι ℂ v=0 := by
        calc
          _ = -((ι ℂ u*ι ℂ u)*(ι ℂ v*ι ℂ v)) := by noncomm_ring
          _ = _ := by rw [ι_sq_zero,zero_mul,neg_zero]
      rw [hh,smul_zero,smul_zero]
theorem pairTerm_commute (c d:ℂ) (u v x y:V) : Commute (pairTerm c u v) (pairTerm d x y) := by
  have h (a b:V) : ι ℂ a*ι ℂ b= -(ι ℂ b*ι ℂ a) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  unfold Commute SemiconjBy pairTerm
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm c d]
  congr 1
  calc
    _ = ι ℂ u * (ι ℂ v*ι ℂ x) * ι ℂ y := by noncomm_ring
    _ = ι ℂ u * (-(ι ℂ x*ι ℂ v)) * ι ℂ y := by rw [h v x]
    _ = -(ι ℂ u*ι ℂ x)*(ι ℂ v*ι ℂ y) := by noncomm_ring
    _ = -(-(ι ℂ x*ι ℂ u)) * (-(ι ℂ y*ι ℂ v)) := by rw [h u x,h v y]
    _ = -(ι ℂ x)*(ι ℂ u*ι ℂ y)*ι ℂ v := by noncomm_ring
    _ = -(ι ℂ x)*(-(ι ℂ y*ι ℂ u))*ι ℂ v := by rw [h u y]
    _ = _ := by noncomm_ring
def pairFactor (b:ℂ×V×V) : E := 1+pairTerm b.1 b.2.1 b.2.2
def inverseFactor (b:ℂ×V×V) : E := 1-pairTerm b.1 b.2.1 b.2.2
theorem pairFactor_inv (b:ℂ×V×V) : pairFactor b*inverseFactor b=1 := by
  unfold pairFactor inverseFactor
  calc
    _ = 1-pairTerm b.1 b.2.1 b.2.2*pairTerm b.1 b.2.1 b.2.2 := by noncomm_ring
    _ = _ := by rw [pairTerm_square,sub_zero]
theorem pairFactor_reverse_inv (b:ℂ×V×V) : inverseFactor b*pairFactor b=1 := by
  unfold pairFactor inverseFactor
  calc
    _ = 1-pairTerm b.1 b.2.1 b.2.2*pairTerm b.1 b.2.1 b.2.2 := by noncomm_ring
    _ = _ := by rw [pairTerm_square,sub_zero]
theorem finite_contact_cancel (L:List (ℂ×V×V)) :
    (L.map pairFactor).prod*(L.reverse.map inverseFactor).prod=1 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,List.map_nil,List.prod_nil,mul_one]
    rw [mul_assoc,←mul_assoc (L.map pairFactor).prod,ih,one_mul,pairFactor_inv]
theorem finite_contact_cancel_left (L:List (ℂ×V×V)) :
    (L.reverse.map inverseFactor).prod*(L.map pairFactor).prod=1 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,List.map_nil,List.prod_nil,mul_one]
    rw [mul_assoc (L.reverse.map inverseFactor).prod,←mul_assoc (inverseFactor b),pairFactor_reverse_inv,one_mul,ih]
#print axioms pairTerm_square
#print axioms pairTerm_commute
#print axioms pairFactor_inv
#print axioms pairFactor_reverse_inv
#print axioms finite_contact_cancel
#print axioms finite_contact_cancel_left
end
end XuGap.ActualU2ExteriorContactProduct
