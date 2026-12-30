import MassLift.DegreeThree
import LatticeDag.TwistedReal

/-! Identify the plus label in the classical quotient. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap LatticeDag
open XuGap.ActualFiniteSU2OverlapU01
open GoT
open LatticeGap.Xi (plusRaw)


/-- Keep both orderings in the free algebra. -/
theorem plus_expression :
    plusRaw = (1 / 2 : ℂ) • (singletRaw 1 0 - singletRaw 0 1) := by
  unfold plusRaw
  rw [LatticeDag.Xi.plus_matrix, LatticeDag.Xi.plus_sum
    (fun α a => FreeAlgebra.ι ℂ (Letter.gluino [] α, a))]
  simp [singletRaw, LatticeGap.word, Finset.sum_sub_distrib]

theorem plus_mem : plusRaw ∈ polyDim 6 := by
  rw [plus_expression]
  exact Submodule.smul_mem _ _ (sub_mem (singletRaw_mem 1 0) (singletRaw_mem 0 1))

def plusName : Third := labelOf plusRaw plus_mem

theorem singlet_swap (α β : Fin 4) :
    frozen.value (singletRaw α β) + frozen.value (singletRaw β α) = 0 := by
  simp only [singletRaw, LatticeGap.word, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_sum, map_mul, frozen_spin]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => ExteriorAlgebra.ι_add_mul_swap _ _

/-- The sign is fixed by chargeSpin, including the factor one half. -/
theorem plus_sign : plusName.val = -singlet 0 1 := by
  have h := singlet_swap 1 0
  rw [← eq_neg_iff_add_eq_zero] at h
  have he := (class_iff plus_mem (neg_mem (singletRaw_mem 0 1))).2 (by
    rw [plus_expression, map_smul, map_sub, map_neg, h, sub_eq_add_neg, ← two_smul ℂ, smul_smul]
    norm_num)
  rw [map_neg] at he
  exact Subtype.ext he

theorem plus_live : plusName.val ∉ freeNull := by
  rw [plus_sign]
  exact fun h => singlet_not_freeNull (by simpa using neg_mem h)

theorem plus_ne : plusName.val ≠ 0 :=
  fun h => plus_live (h.symm ▸ freeNull.zero_mem)

#print axioms MassLift.plus_expression
#print axioms MassLift.plus_mem
#print axioms MassLift.plusName
#print axioms MassLift.singlet_swap
#print axioms MassLift.plus_sign
#print axioms MassLift.plus_live
#print axioms MassLift.plus_ne

end MassLift
end
