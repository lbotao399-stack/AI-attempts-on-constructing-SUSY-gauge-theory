import Su2Block.Haar

/-! The untransported cell mean is a coisometry. Each coarse spin and color component has exactly 81 preimages in the original slot type. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def slotCells (n : ℕ) : (Slot n × Site 3) ≃ Slot (n*3) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (cells n) (Equiv.refl _)))

def home (j : Slot (n*3)) : Slot n := (((cells n).symm j.1).1,j.2)

theorem home_slot (i : Slot n) (u : Site 3) : home (slotCells n (i,u)) = i := by
  change (((cells n).symm (cells n (i.1,u))).1,i.2) = _
  rw [Equiv.symm_apply_apply]

def collapse (n : ℕ) : Matrix (Slot n) (Slot (n*3)) ℂ :=
  fun i j => if i = home j then 1/9 else 0

theorem collapse_orthogonal (n : ℕ) : collapse n * (collapse n)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply,← (slotCells n).sum_comp,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,collapse,home_slot]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.one_apply]
    have h81 : Fintype.card (Site 3) = 81 := by simp [Site]
    rw [h81]
    by_cases hij : i = j
    · subst j
      norm_num
    simp [hij,Ne.symm hij]
  · intro k _ hki
    simp [Ne.symm hki]
  simp

theorem collapse_real (n : ℕ) : (collapse n)ᴴ = (collapse n)ᵀ := by
  ext i j
  by_cases h : j = home i <;> simp [collapse,h]

end XuGap.Su2Construction.Block
end
