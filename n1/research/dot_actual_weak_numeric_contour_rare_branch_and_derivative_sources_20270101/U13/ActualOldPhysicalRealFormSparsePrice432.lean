import ActualOldStationarySpinPositiveMass432
import Paper.Symmetry

/-! Literal native Paper.realForm is !![0,1,0,0;
−1,0,0,0;0,0,0,1;0,0,−1,0]. This gives a sharper actual
reality-image positive path row/column price: one true
signed partner per spin. All zero labels remain in the
original path roster; they contribute zero, not deleted.
Source-only. -/
namespace Step17Source.Occupied.Marked
open ActualCountableColorPath
open scoped BigOperators ENNReal Matrix
noncomputable section

def actualOldPhysicalRealFormPartner432:Equiv.Perm (Fin 4):=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

theorem actualOldPhysicalRealFormEntryNorm432(i j:Fin 4):
    ‖Paper.realForm i j‖=if j=actualOldPhysicalRealFormPartner432 i then 1 else 0:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [Paper.realForm,actualOldPhysicalRealFormPartner432,Equiv.swap_apply_def]

theorem actualOldPhysicalRealFormEntryBound432(i j:Fin 4):‖Paper.realForm i j‖≤1:=by
  rw [actualOldPhysicalRealFormEntryNorm432]
  split <;> norm_num

variable {N:ℕ+}{Read:Type}
local notation "I"=>SpinSite N
variable (A:ActualCountableColorPath I I Read)
local notation "p"=>actualOldPhysicalRealFormPartner432
local notation "R"=>actualStationarySpinRealityImage A

theorem actualOldPhysicalRealitySparseEntryEq432(i j:I)(c d:Fin 3):
    R.positiveEntryMass i j c d=
      A.positiveEntryMass (i.1,p i.2) (j.1,p j.2) c d:=by
  unfold positiveEntryMass
  rw [show R.Path i j=(Σs:Fin 4,Σt:Fin 4,A.Path (i.1,s) (j.1,t)) from rfl,
    ENNReal.tsum_sigma]
  simp_rw [ENNReal.tsum_sigma]
  have h:∀s t q,R.pricedEntry i j ⟨s,⟨t,q⟩⟩ c d=
      if s=p i.2∧t=p j.2 then A.pricedEntry (i.1,s) (j.1,t) q c d else 0:=by
    intro s t q
    unfold pricedEntry
    simp only [actualStationarySpinRealityImage,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,norm_mul,
      norm_starRingEnd,actualOldPhysicalRealFormEntryNorm432]
    by_cases hs:s=p i.2 <;> by_cases ht:t=p j.2 <;> simp [hs,ht]
  simp_rw [h]
  rw [tsum_fintype]
  simp [tsum_fintype]

def actualOldPhysicalRealFormSpinEquiv432:I≃I:=
  Equiv.prodCongr (Equiv.refl (Paper.Lattice N)) p

theorem actualOldPhysicalRealitySparseRowEq432(i:I)(c:Fin 3):
    R.positiveRowMass i c=A.positiveRowMass (i.1,p i.2) c:=by
  unfold positiveRowMass
  simp_rw [actualOldPhysicalRealitySparseEntryEq432]
  exact (actualOldPhysicalRealFormSpinEquiv432 (N:=N)).tsum_eq _

theorem actualOldPhysicalRealitySparseColumnEq432(j:I)(d:Fin 3):
    R.positiveColumnMass j d=A.positiveColumnMass (j.1,p j.2) d:=by
  unfold positiveColumnMass
  simp_rw [actualOldPhysicalRealitySparseEntryEq432]
  exact (actualOldPhysicalRealFormSpinEquiv432 (N:=N)).tsum_eq _

theorem actualOldPhysicalRealityAverageSparseRow432(b:ℝ≥0∞)
    (h:∀i c,A.positiveRowMass i c≤b)(i:I)(c:Fin 3):
    (actualStationarySpinRealityAverage A).positiveRowMass i c≤b:=by
  unfold actualStationarySpinRealityAverage
  rw [positiveRowMass_scale,positiveRowMass_add,actualOldPhysicalRealitySparseRowEq432]
  exact (mul_le_mul_left' (add_le_add (h i c) (h (i.1,p i.2) c)) _).trans_eq (by norm_num;ring)

theorem actualOldPhysicalRealityAverageSparseColumn432(b:ℝ≥0∞)
    (h:∀j d,A.positiveColumnMass j d≤b)(j:I)(d:Fin 3):
    (actualStationarySpinRealityAverage A).positiveColumnMass j d≤b:=by
  unfold actualStationarySpinRealityAverage
  rw [positiveColumnMass_scale,positiveColumnMass_add,actualOldPhysicalRealitySparseColumnEq432]
  exact (mul_le_mul_left' (add_le_add (h j d) (h (j.1,p j.2) d)) _).trans_eq (by norm_num;ring)

end Step17Source.Occupied.Marked
