import SelectedSector.GridAxis

/-! Closing all four momentum coordinates with the same mesh. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000



theorem axis_sum (x : FourMomentum) : (∑ i, component i x • coordinateAxis i) = x := by
  rw [Fin.sum_univ_succ]
  simp only [component_zero,component_succ,coordinateAxis,Fin.cases_zero,Fin.cases_succ]
  apply Prod.ext
  · simp [Prod.fst_sum]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three,EuclideanSpace.single_apply]

def displace (x : FourMomentum) (n : ℕ) :=
  difference n (gridDigits (fun i => max (-component i x) 0) n)
    (gridDigits (fun i => max (component i x) 0) n)

theorem grid_expand (x : FourMomentum) (n : ℕ) :
    displace x n = ∑ i, (digitRatio (max (component i x) 0) n -
        digitRatio (max (-component i x) 0) n) • coordinateAxis i := by
  simp only [displace,difference,actualFarPoint,digits,sub_smul,
    Finset.sum_sub_distrib,digitRatio]
  abel

theorem grid_dense (x : FourMomentum) : Tendsto (displace x) atTop (𝓝 x) := by
  have h (i : Fin 4) : Tendsto (fun n => (digitRatio (max (component i x) 0) n -
      digitRatio (max (-component i x) 0) n) • coordinateAxis i)
      atTop (𝓝 (component i x • coordinateAxis i)) := by
    have hl := (digit_limit _ (le_max_right (component i x) 0)).sub
      (digit_limit _ (le_max_right (-component i x) 0))
    rw [show max (component i x) 0 - max (-component i x) 0 = component i x by
      cases le_total (component i x) 0 with
      | inl h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      | inr h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring] at hl
    exact hl.smul_const _
  have ht := tendsto_finset_sum Finset.univ (fun i _ => h i)
  rw [axis_sum] at ht
  exact ht.congr' (Eventually.of_forall fun n => (grid_expand x n).symm)

#print axioms XuGap.SelectedSector.axis_sum
#print axioms XuGap.SelectedSector.displace
#print axioms XuGap.SelectedSector.grid_expand
#print axioms XuGap.SelectedSector.grid_dense
end XuGap.SelectedSector
