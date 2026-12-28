import XuGap.ChiralSubspace
import XuGap.ProjectionDilation

/-!
# The rank difference and unsaturated kernel

A plus mass pencil can be regular only when every old zero mode is
plus. It maps onto the ordinary minus slots through its unchanged
minus rows. The rank difference is then the original nullity.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem plusWeight.kernel_le {m : MajoranaPairs n → ℝ} (h : plusWeight m)
    (hD : obeysGW D) (hr : (pairPencil D m).det ≠ 0) :
    LinearMap.ker D.mulVecLin ≤ LinearMap.range (shiftedPlus D).mulVecLin :=
  fun x hx => ⟨x,(h.chiral_kernel hD hr hx).2⟩

theorem plusWeight.range_minus {m : MajoranaPairs n → ℝ} (h : plusWeight m)
    (hD : obeysGW D) (hr : (pairPencil D m).det ≠ 0) :
    LinearMap.range (D.mulVecLin.comp (LinearMap.range (shiftedPlus D).mulVecLin).subtype) =
      LinearMap.range (ordinaryMinus n).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨⟨_,y,rfl⟩,rfl⟩
    refine ⟨pairPencil D m *ᵥ y, ?_⟩
    change ordinaryMinus n *ᵥ (pairPencil D m *ᵥ y) = D *ᵥ (shiftedPlus D *ᵥ y)
    rw [mulVec_mulVec, h.project_pencil hD, mulVec_mulVec]
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((pairPencil D m).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hr)) y
    refine ⟨⟨shiftedPlus D *ᵥ z, z, rfl⟩,?_⟩
    change D *ᵥ (shiftedPlus D *ᵥ z) = ordinaryMinus n *ᵥ (pairPencil D m *ᵥ z)
    rw [mulVec_mulVec, mulVec_mulVec, h.project_pencil hD]

theorem plusWeight.rank_balance {m : MajoranaPairs n → ℝ} (h : plusWeight m)
    (hD : obeysGW D) (hr : (pairPencil D m).det ≠ 0) :
    finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin) =
      finrank ℂ (LinearMap.range (ordinaryMinus n).mulVecLin) +
        finrank ℂ (LinearMap.ker D.mulVecLin) := by
  have he := LinearMap.finrank_range_add_finrank_ker
    (D.mulVecLin.comp (LinearMap.range (shiftedPlus D).mulVecLin).subtype)
  rw [h.range_minus hD hr] at he
  rw [← (Submodule.comapSubtypeEquivOfLe (h.kernel_le hD hr)).finrank_eq]
  exact he.symm

theorem obeysGW.four_difference (h : obeysGW D)
    (hd : 16 * (rightDilation D).det = (leftDilation n).det) :
    finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin) =
      finrank ℂ (LinearMap.range (ordinaryMinus n).mulVecLin) + 4 := by
  have hl := det_dilation_of_projection (ordinaryMinus_square n) _ (leftDilation_cancel n)
  have hr := det_dilation_of_projection h.shifted_square _ h.right_cancel
  have hn : (rightDilation D).det ≠ 0 := by
    apply left_ne_zero_of_mul (b := (2 : ℂ)^finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin))
    rw [hr]
    exact pow_ne_zero _ (by norm_num)
  have he : (2 : ℂ)^finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin) =
      (2 : ℂ)^(finrank ℂ (LinearMap.range (ordinaryMinus n).mulVecLin) + 4) := by
    apply mul_left_cancel₀ hn
    rw [hr, ← hl, ← hd, pow_add]
    ring
  apply (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).injective
  exact_mod_cast he

theorem plusWeight.four_kernel {m : MajoranaPairs n → ℝ} (h : plusWeight m)
    (hD : obeysGW D) (hr : (pairPencil D m).det ≠ 0)
    (hd : 16 * (rightDilation D).det = (leftDilation n).det) :
    finrank ℂ (LinearMap.ker D.mulVecLin) = 4 :=
  Nat.add_left_cancel ((h.rank_balance hD hr).symm.trans (hD.four_difference hd))

end XuGap

#print axioms XuGap.plusWeight.kernel_le
#print axioms XuGap.plusWeight.range_minus
#print axioms XuGap.plusWeight.rank_balance
#print axioms XuGap.obeysGW.four_difference
#print axioms XuGap.plusWeight.four_kernel
