import ActualOldHistoryBinomialPositivePhysicalMass432
import ActualStationaryGraphHav432

/-! Positive entry/row/column cost of the actual spin spatial
and realForm labelled path push. Explicit native unitary-entry
receipts are named because actual imported SpinPin source is
not recovered here. No signed sum or cancellation used.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
open ActualCountableColorPath
noncomputable section
variable {N:ℕ+}{Read:Type}
local notation "I"=>SpinSite N
variable (A:ActualCountableColorPath I I Read)

theorem actualOldPathAdjPositiveEntryEq432(i j:I)(c d:Fin 3):
    A.adj.positiveEntryMass i j c d=A.positiveEntryMass j i d c:=by
  apply tsum_congr
  intro p
  simp [positiveEntryMass,pricedEntry,ActualCountableColorPath.adj,Matrix.conjTranspose_apply,norm_star]
theorem actualOldPathAdjPositiveRowEq432(i:I)(c:Fin 3):
    A.adj.positiveRowMass i c=A.positiveColumnMass i c:=by
  simp only [positiveRowMass,positiveColumnMass,actualOldPathAdjPositiveEntryEq432]
theorem actualOldPathAdjPositiveColumnEq432(j:I)(d:Fin 3):
    A.adj.positiveColumnMass j d=A.positiveRowMass j d:=by
  simp only [positiveRowMass,positiveColumnMass,actualOldPathAdjPositiveEntryEq432]

variable (h:ActualStationaryHChannel)(t:Paper.Lattice N)
local notation "inv"=>actualStationaryHSpatialInv h t
local notation "R"=>actualStationaryHPin h
variable (hPin:∀a b,‖R a b‖≤1)
local notation "P"=>actualStationarySpinSpatialPush h t A

theorem actualOldSpinSpatialPositiveEntry432(i j:I)(c d:Fin 3):
    P.positiveEntryMass i j c d≤
      ∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (inv i.1,s) (inv j.1,u) c d:=by
  unfold positiveEntryMass
  rw [show P.Path i j=(Σs:Fin 4,Σu:Fin 4,A.Path (inv i.1,s) (inv j.1,u)) from rfl,
    ENNReal.tsum_sigma]
  simp_rw [ENNReal.tsum_sigma]
  apply ENNReal.tsum_le_tsum
  intro s
  apply ENNReal.tsum_le_tsum
  intro u
  apply ENNReal.tsum_le_tsum
  intro q
  unfold pricedEntry
  simp only [actualStationarySpinSpatialPush,Matrix.smul_apply,smul_eq_mul,norm_mul,
    norm_starRingEnd]
  apply ENNReal.ofReal_le_ofReal
  have hp:‖R i.2 s‖*‖R j.2 u‖≤1:=
    (mul_le_of_le_one_right (norm_nonneg _) (hPin _ _)).trans (hPin _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hp)
    (A.weight_nonneg _ _ _)

variable (hReal:∀a b,‖Paper.realForm a b‖≤1)
local notation "Q"=>actualStationarySpinRealityImage A
theorem actualOldSpinRealityPositiveEntry432(i j:I)(c d:Fin 3):
    Q.positiveEntryMass i j c d≤
      ∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (i.1,s) (j.1,u) c d:=by
  unfold positiveEntryMass
  rw [show Q.Path i j=(Σs:Fin 4,Σu:Fin 4,A.Path (i.1,s) (j.1,u)) from rfl,
    ENNReal.tsum_sigma]
  simp_rw [ENNReal.tsum_sigma]
  apply ENNReal.tsum_le_tsum
  intro s
  apply ENNReal.tsum_le_tsum
  intro u
  apply ENNReal.tsum_le_tsum
  intro q
  unfold pricedEntry
  simp only [actualStationarySpinRealityImage,Matrix.smul_apply,smul_eq_mul,norm_mul,
    Matrix.map_apply,norm_starRingEnd]
  apply ENNReal.ofReal_le_ofReal
  have hp:‖Paper.realForm i.2 s‖*‖Paper.realForm j.2 u‖≤1:=
    (mul_le_of_le_one_right (norm_nonneg _) (hReal _ _)).trans (hReal _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hp)
    (A.weight_nonneg _ _ _)

/-- Exact inverse spatial permutation; finite physical target
site reindex costs no volume factor. -/
def actualOldStationarySpatialEquiv432:Paper.Lattice N≃Paper.Lattice N where
  toFun:=inv
  invFun:=actualStationaryHSpatial h t
  left_inv:=actualStationaryHSpatialInv_right h t
  right_inv:=actualStationaryHSpatialInv_left h t

/-- The complete opposite physical spin label is irrelevant
in the upper envelope; true internal u remains. This costs
one factor 4 for the outer opposite spin and one factor 4
for the original fixed-side spin s. -/
theorem actualOldSpinPushCompleteRowPrice432
    (f:Paper.Lattice N≃Paper.Lattice N)(B:ActualCountableColorPath I I Read)
    (hb:∀i j c d,B.positiveEntryMass i j c d≤
      ∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (f i.1,s) (f j.1,u) c d)
    (b:ℝ≥0∞)(hA:∀i c,A.positiveRowMass i c≤b)(i:I)(c:Fin 3):
    B.positiveRowMass i c≤16*b:=by
  unfold positiveRowMass
  calc
    _≤∑'j:I,∑'d:Fin 3,∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (f i.1,s) (f j.1,u) c d:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun d=>hb i j c d))
    _=4*∑'s:Fin 4,A.positiveRowMass (f i.1,s) c:=by
      -- All reordered sums are finite nonnegative. Reindex f
      -- on the actual physical site; combine internal u with it.
      simp only [positiveRowMass,ENNReal.tsum_prod,tsum_fintype]
      simp [←f.sum_comp,Finset.sum_comm,Finset.sum_mul,Finset.mul_sum]
    _≤4*∑'s:Fin 4,b:=mul_le_mul_left' (ENNReal.tsum_le_tsum (fun s=>hA (f i.1,s) c)) _
    _=16*b:=by simp [tsum_fintype];ring

theorem actualOldSpinPushCompleteColumnPrice432
    (f:Paper.Lattice N≃Paper.Lattice N)(B:ActualCountableColorPath I I Read)
    (hb:∀i j c d,B.positiveEntryMass i j c d≤
      ∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (f i.1,s) (f j.1,u) c d)
    (b:ℝ≥0∞)(hA:∀j d,A.positiveColumnMass j d≤b)(j:I)(d:Fin 3):
    B.positiveColumnMass j d≤16*b:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,∑'s:Fin 4,∑'u:Fin 4,A.positiveEntryMass (f i.1,s) (f j.1,u) c d:=
      ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>hb i j c d))
    _=4*∑'u:Fin 4,A.positiveColumnMass (f j.1,u) d:=by
      rw [ENNReal.tsum_prod]
      simp [positiveColumnMass,ENNReal.tsum_prod,tsum_fintype,←f.sum_comp,
        Finset.sum_comm,Finset.sum_mul,Finset.mul_sum]
    _≤4*∑'u:Fin 4,b:=mul_le_mul_left' (ENNReal.tsum_le_tsum (fun u=>hA (f j.1,u) d)) _
    _=16*b:=by simp [tsum_fintype];ring

end Step17Source.Occupied.Marked
