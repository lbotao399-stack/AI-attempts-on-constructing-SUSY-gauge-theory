import XuGap.ActualU2ExteriorContactProduct
import XuGap.ActualU2LocalContact
import XuGap.ActualU2ChargeExact
namespace XuGap.ActualU2ActualExteriorContact
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2ExteriorContactProduct ActualU2LocalContact ActualU2ChargeOrientation ActualU2PairPfStandard
abbrev ContactExterior (n:ℕ):=ExteriorAlgebra ℂ (Fin (slotCount n)→ℂ)
def contactPairList (n:ℕ) : List (ℂ × (Fin (slotCount n)→ℂ) × (Fin (slotCount n)→ℂ)) :=
  List.ofFn (fun j:Fin (pairCount n)=> (-pairWeight n j,
    Pi.single (chargePairPerm n (pairCanonical n (j,0))) 1,
    Pi.single (chargePairPerm n (pairCanonical n (j,1))) 1))
def actualContactExteriorProduct (n:ℕ) : ContactExterior n :=
  ((contactPairList n).map pairFactor).prod
def actualAuxiliaryExteriorProduct (n:ℕ) : ContactExterior n :=
  ((contactPairList n).reverse.map inverseFactor).prod
theorem actual_exterior_contact_cancels (n:ℕ) :
    actualContactExteriorProduct n*actualAuxiliaryExteriorProduct n=1 :=
  finite_contact_cancel (contactPairList n)
theorem actual_exterior_contact_cancels_left (n:ℕ) :
    actualAuxiliaryExteriorProduct n*actualContactExteriorProduct n=1 :=
  finite_contact_cancel_left (contactPairList n)
theorem contact_coefficient_exact (n:ℕ) [NeZero n] (j:Fin (pairCount n)) :
    (orderedMatrix ((charge:Op n)⁻¹))
        (chargePairPerm n (pairCanonical n (j,0)))
        (chargePairPerm n (pairCanonical n (j,1)))= -pairWeight n j := by
  rw [actual_contact_inverse]
  have h:=ordered_charge_pair_reindex n
  have h1:=congrFun (congrFun h (pairCanonical n (j,0))) (pairCanonical n (j,1))
  have h2 : (orderedMatrix (charge:Op n)) (chargePairPerm n (pairCanonical n (j,0)))
      (chargePairPerm n (pairCanonical n (j,1)))=pairWeight n j := by
    simpa [Matrix.reindex_apply,Matrix.submatrix_apply,pairMatrix] using h1.symm
  change -(orderedMatrix (charge:Op n)) _ _=_
  rw [h2]
#print axioms actual_exterior_contact_cancels
#print axioms actual_exterior_contact_cancels_left
#print axioms contact_coefficient_exact
end
end XuGap.ActualU2ActualExteriorContact
