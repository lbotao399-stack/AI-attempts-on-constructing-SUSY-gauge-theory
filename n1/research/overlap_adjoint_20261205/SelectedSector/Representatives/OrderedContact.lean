import LatticeDag.Ordered.Bridge
import XuGap.ActualU2SpinReality

/-! The contact map of the ordered-field statement on slot monomials.
At length two the sign is fixed by the first removed position. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

theorem order_mon (l : List (Slot n)) :
    LatticeDag.Ordered.order (Exchange.mon l) = orderWord l := by
  have h : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) (Exchange.mon l) =
      Finsupp.single (FreeMonoid.ofList l) (1 : ℂ) := by
    induction l with
    | nil => rw [Exchange.mon_nil,map_one]; rfl
    | cons i l ih =>
      rw [Exchange.mon_cons,map_mul,ih]
      have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n))
          (FreeAlgebra.ι ℂ i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : ℂ) := by
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
      rw [e]
      erw [MonoidAlgebra.single_mul_single]
      rw [one_mul]; rfl
  rw [LatticeDag.Ordered.order,LinearMap.comp_apply]
  erw [h,Finsupp.linearCombination_single]
  rw [one_smul]; rfl

def contacts (n : ℕ) [NeZero n] : Obs n →ₗ[ℂ] Obs n :=
  LinearMap.id - LatticeDag.Ordered.order

theorem contacts_apply (P : Obs n) :
    contacts n P = P - LatticeDag.Ordered.order P := rfl

theorem contacts_one : contacts n 1 = 0 := by
  rw [contacts_apply,← Exchange.mon_nil,order_mon,orderWord,Exchange.mon_nil,sub_self]

theorem contacts_single (i : Slot n) : contacts n (FreeAlgebra.ι ℂ i) = 0 := by
  have e := order_mon [i]
  simp [Exchange.mon,orderWord] at e
  rw [contacts_apply,e,sub_self]

theorem contacts_row (v : Slot n → ℂ) : contacts n (LatticeGap.row v) = 0 := by
  simp [LatticeGap.row,map_sum,contacts_single]

theorem contacts_two (i j : Slot n) :
    contacts n (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) = charge i j • (1 : Obs n) := by
  have e := order_mon [i,j]
  simp [Exchange.mon,orderWord,LatticeDag.Ordered.contact] at e
  rw [contacts_apply,e,sub_sub_cancel]

theorem contacts_skew (i j : Slot n) :
    contacts n (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) =
      -contacts n (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i) := by
  have e : charge i j = -charge j i :=
    congrArg (fun M : Op n => M j i) (ActualU2SpinReality.charge_transpose (n := n))
  rw [contacts_two,contacts_two,e,neg_smul]

#print axioms XuGap.SelectedSector.order_mon
#print axioms XuGap.SelectedSector.contacts
#print axioms XuGap.SelectedSector.contacts_apply
#print axioms XuGap.SelectedSector.contacts_one
#print axioms XuGap.SelectedSector.contacts_single
#print axioms XuGap.SelectedSector.contacts_row
#print axioms XuGap.SelectedSector.contacts_two
#print axioms XuGap.SelectedSector.contacts_skew
end XuGap.SelectedSector
