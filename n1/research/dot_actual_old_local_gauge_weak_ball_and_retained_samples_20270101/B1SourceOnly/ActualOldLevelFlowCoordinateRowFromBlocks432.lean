import ActualOldLevelFlowFixedReferenceCoordinateCap432
import LevelFlow.Cost

/-! Native LevelFlow computed actual main and lower blocks
supply the finite coefficient row bound, with incoming ratio
and actual divided-position count retained. There is no
extra dimension/volume dependence on the lattice. -/
noncomputable section
open scoped BigOperators
open LatticeGap WeightTurn ReadingFit
namespace LevelFlow
variable {d:ℕ}
def actualOldLayerFixedCoordinateCurrency432(d:ℕ)(i:Index Unit d):ℝ:=
  ∑j:Index Unit d,(size (field j):ℝ)*fee i j

def actualOldLayerFixedCoordinateCeil432(d:ℕ):ℝ:=
  1+∑i:Index Unit d,actualOldLayerFixedCoordinateCurrency432 d i

theorem actualOldLayerFixedCoordinateCurrency_nonneg432(i:Index Unit d):
    0≤actualOldLayerFixedCoordinateCurrency432 d i:=by
  unfold actualOldLayerFixedCoordinateCurrency432
  exact Finset.sum_nonneg fun j hj=>mul_nonneg (by positivity) (fee_nonneg i j)

theorem actualOldLayerFixedCoordinateCeil_large432(i:Index Unit d):
    actualOldLayerFixedCoordinateCurrency432 d i≤actualOldLayerFixedCoordinateCeil432 d:=by
  unfold actualOldLayerFixedCoordinateCeil432
  exact (Finset.single_le_sum (fun j hj=>actualOldLayerFixedCoordinateCurrency_nonneg432 j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem actualOldLayerCoordinateRowFromBlocks432(S:Layer Field d)
    (A Z:ℝ)(hA:0≤A)(hZ:0≤Z)
    (hScale:∀j:Index Unit d,‖S.ratio^order (jet j)‖≤Z)
    (hMain:∀i:Index Unit d,∀k l:Fin (size (field i)),
      ‖(Module.finBasis ℂ (Field (field i))).repr
        (mainBlock S.tests S.incoming (field i)
          (Module.finBasis ℂ (Field (field i)) l)) k‖≤A)
    (hLower:∀i j:Index Unit d,∀e:i≠j,∀h:lower i j,
      ∀k:Fin (size (field i)),∀l:Fin (size (field j)),
      ‖(Module.finBasis ℂ (Field (field i))).repr
        (restBlock S.tests S.incoming (field j)
          (Module.finBasis ℂ (Field (field j)) l) (residual h e)) k‖≤A):
    actualOldLayerCoordinateRowCap432 S (Z*A*actualOldLayerFixedCoordinateCeil432 d):=by
  intro i k
  have hEntry:∀j:Index Unit d,∀l:Fin (size (field j)),
    ‖(Module.finBasis ℂ (Field (field i))).repr
      (LevelFlow.coeff S.tests S.incoming S.ratio i j
        (Module.finBasis ℂ (Field (field j)) l)) k‖≤Z*A*fee i j:=by
    intro j l
    by_cases e:i=j
    · subst j
      rw [LevelFlow.coeff,LinearMap.smul_apply,pivot,map_smul]
      simp only [Finsupp.smul_apply,norm_smul,fee,if_pos (self_lower i),tsub_self,count_zero,norm_one,mul_one]
      exact mul_le_mul (hScale i) (hMain i k l) (norm_nonneg _) hZ
    · by_cases h:lower i j
      · rw [six S.tests S.incoming S.ratio e h,map_smul]
        simp only [Finsupp.smul_apply,norm_smul,norm_mul,fee,if_pos h]
        calc
          _≤Z*‖count (jet i-jet j)‖*A:=by
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hScale j) (norm_nonneg _))
              (hLower i j e h k l) (norm_nonneg _) (by positivity)
          _=Z*A*‖count (jet i-jet j)‖:=by ring
      · rw [LevelFlow.coeff,LinearMap.smul_apply,outside S.tests S.incoming h,LinearMap.zero_apply,smul_zero,map_zero]
        simp [fee,h]
  calc
    _≤∑j:Index Unit d,∑l:Fin (size (field j)),Z*A*fee i j:=
      Finset.sum_le_sum fun j hj=>Finset.sum_le_sum fun l hl=>hEntry j l
    _=Z*A*actualOldLayerFixedCoordinateCurrency432 d i:=by
      unfold actualOldLayerFixedCoordinateCurrency432
      simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _≤_:=mul_le_mul_of_nonneg_left (actualOldLayerFixedCoordinateCeil_large432 i) (mul_nonneg hZ hA)

end LevelFlow
