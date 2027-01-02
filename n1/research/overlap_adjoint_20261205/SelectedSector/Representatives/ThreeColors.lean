import SelectedSector.ContactClass

/-! The three-color contribution to the contact at dimension 9/2.
A pair can contract only at equal color. Every such cubic monomial
is removed by the four rotations used in MassLift. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

theorem four_triple (u v w : Letter) (j k l : Fin 3) :
    MassLift.four (word [(u,j),(v,k),(w,l)]) =
      if j ≠ k ∧ j ≠ l ∧ k ≠ l then (4:ℂ) • word [(u,j),(v,k),(w,l)] else 0 := by
  simp only [MassLift.four_apply,word,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,map_mul,MassLift.rotate_half]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> module

theorem triple_no_pair (i j k : Slot n) (e : charge i j = 0)
    (f : charge i k = 0) (g : charge j k = 0) :
    contacts n (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k)) = 0 := by
  have h := order_mon [i,j,k]
  simp [Exchange.mon,orderWord,LatticeDag.Ordered.contact,Fin.sum_univ_two,e,f,g] at h
  rw [contacts_apply,h,sub_self]

theorem contact_cubic (a : ℝ) (U : Config n) (x : Site n)
    (α β γ : Fin 4) (j k l : Fin 3) :
    contacts n (polyAt a U x (MassLift.four
      (word [(.gluino [] α,j),(.gluino [] β,k),(.gluino [] γ,l)]))) = 0 := by
  rw [four_triple]
  split
  next h =>
      simp only [map_smul,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,polyAt,map_mul,FreeAlgebra.lift_ι_apply,unshifted_gluino,smul_mul_smul_comm]
      rw [triple_no_pair _ _ _ (by simp [charge,liftSpin,h.1])
        (by simp [charge,liftSpin,h.2.1]) (by simp [charge,liftSpin,h.2.2]),smul_zero,smul_zero]
  next => rw [map_zero,map_zero]

#print axioms XuGap.SelectedSector.four_triple
#print axioms XuGap.SelectedSector.triple_no_pair
#print axioms XuGap.SelectedSector.contact_cubic
end XuGap.SelectedSector
