import XuGap.TurnedKernel
import XuGap.SourceCoordinates
import XuGap.SourceTransport

/-!
# The eight minimal insertions in a flat admissible field

The origin and the two colours reversed by quaternion i read all
zero modes. Eight rows suffice. Fewer rows, even arbitrary smeared
rows, give zero at this field.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem majoranaMatrix_kernel (U : BoxGauge n) (v : FullSlot n → ℂ) :
    majoranaMatrix U 0 *ᵥ v = 0 ↔ physicalOverlap U *ᵥ v = 0 := by
  rw [majoranaMatrix, massiveOverlap_zero, ← mulVec_mulVec]
  constructor
  · intro h
    have hh := congrArg (fun w => star (chargeForm n) *ᵥ w) h
    change star (chargeForm n) *ᵥ (chargeForm n *ᵥ (physicalOverlap U *ᵥ v)) =
      star (chargeForm n) *ᵥ (0 : FullSlot n → ℂ) at hh
    rwa [mulVec_zero, mulVec_mulVec, unitary.star_mul_self_of_mem chargeForm_unitary,
      one_mulVec] at hh
  · intro h
    rw [h, mulVec_zero]

theorem majoranaMatrix_kernel_eq (U : BoxGauge n) :
    LinearMap.ker (majoranaMatrix U 0).mulVecLin =
    LinearMap.ker (physicalOverlap U).mulVecLin := by
  ext v
  exact majoranaMatrix_kernel U v

def originModes (n : ℕ) (k : Paired ChiralPair) : FullSlot n := (k.1,0,k.2.succ)

theorem originModes_injective (n : ℕ) : Function.Injective (originModes n) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  simpa [originModes] using h

theorem originModes_read (n : ℕ) [NeZero n] :
    readsKernel (majoranaMatrix (turnedBox n) 0) (originModes n) := by
  constructor
  · intro v hv he
    have hh := turnedModes_complete ((majoranaMatrix_kernel _ _).mp hv)
    have hz : readModes v = 0 := funext he
    rw [← hh, hz]
    funext ⟨s,x,a⟩
    fin_cases a <;> simp [turnedModes]
  · intro w
    exact ⟨turnedModes n w, (majoranaMatrix_kernel _ _).mpr (turnedModes_zero n w),
      fun k => congrFun (readModes_left n w) k⟩

theorem turnedBox_unsaturated {K P : Type*}
    [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
    (e : (K ⊕ Paired P) ≃ FullSlot n) (B : Matrix K (FullSlot n) ℂ)
    (hk : Fintype.card K < 8) :
    sourceTop e (majoranaMatrix (turnedBox n) 0) B = 0 := by
  apply sourceTop_unsaturated _ _ (majoranaMatrix_skew _ _)
  rw [majoranaMatrix_kernel_eq, turnedBox_nullity]
  exact hk

theorem turnedBox_saturates {P : Type*} [Fintype P] [DecidableEq P]
    (e : (ChiralPair ⊕ P) ≃ MajoranaPairs n) :
    orderedInsertion e (majoranaMatrix (turnedBox n) 0) (coordinateRows (originModes n)) ≠ 0 := by
  rw [orderedInsertion_slots]
  exact sourceTop_saturates _ _ (majoranaMatrix_skew _ _) _ (originModes_injective n)
    (originModes_read n)

end XuGap

#print axioms XuGap.majoranaMatrix_kernel
#print axioms XuGap.majoranaMatrix_kernel_eq
#print axioms XuGap.originModes_injective
#print axioms XuGap.originModes_read
#print axioms XuGap.turnedBox_unsaturated
#print axioms XuGap.turnedBox_saturates
