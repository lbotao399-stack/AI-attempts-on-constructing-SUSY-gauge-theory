import PairedWords.RawSlot
import TwistedVacuum.Result

/-! The mixed anticommutator is precisely the same matrix as the contact of the lattice statement. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

theorem spin_contact (i j : Fin 4) :
    chargeSpin i j =
      if partner i = j then -(takeD false i * takeC true j + takeC false i * takeD true j)
      else 0 := by
  rw [charge_entries]
  fin_cases i <;> fin_cases j <;> norm_num [partner,takeD,takeC,orientation] <;>
    split <;> first | rfl | contradiction

theorem ac_contact (h : Filled F occupation) (i j : Slot n) :
    ac (col F false i) (col F true j) = contact i j • (1 : A) := by
  rcases i with ⟨x,i,c⟩
  rcases j with ⟨y,j,d⟩
  simp only [col,field,ac_scale,scale_ac,spinor,ac_add,add_ac,ac_letter h,
    contraction,Prod.mk.injEq,partner_eq i j,ne_eq,not_true_eq_false,
    Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,false_and,true_and,
    ite_false,zero_smul,smul_zero,zero_add,add_zero,contact,charge,liftSpin,spin_contact]
  by_cases e : x = y ∧ c = d
  · by_cases t : partner i = j
    · simp only [e.1,e.2,t,if_true,and_self,one_smul,smul_smul,← add_smul]
      congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [e,t]
  · have u : ¬ (x = y ∧ partner i = j ∧ c = d) := fun p => e ⟨p.1,p.2.2⟩
    simp [e,u]

#print axioms PairedWords.spin_contact
#print axioms PairedWords.ac_contact

end PairedWords
end
