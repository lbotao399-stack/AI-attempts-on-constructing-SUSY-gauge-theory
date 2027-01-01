import ExactContacts.Six

/-! # Literal coefficients and nonvanishing at dimension three -/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.NameList
namespace ExactContacts

theorem singlet_swap (α β : Fin 4) : singletRaw α β + singletRaw β α ∈ classicalZero := by
  apply (Submodule.mem_iInf _).mpr
  intro Φ
  change Φ.value (singletRaw α β + singletRaw β α) = 0
  simp only [singletRaw,word_cons,word_nil,mul_one,map_add,map_sum,map_mul,
    Smooth.value,FreeAlgebra.lift_ι_apply,Smooth.factor,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => ExteriorAlgebra.ι_add_mul_swap _ _

theorem singlet_alternating (α β : Fin 4) :
    (LatticeGap.singlet α β).val =
      classicalZero.mkQ ((1/2 : ℂ) • (singletRaw α β - singletRaw β α)) := by
  have d : classicalZero.mkQ (singletRaw α β + singletRaw β α) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (singlet_swap α β)
  rw [map_add] at d
  change classicalZero.mkQ (singletRaw α β) = _
  rw [map_smul,map_sub,eq_neg_of_add_eq_zero_right d]
  module

theorem section_singlet (α β : Fin 4) :
    sectionMap (LatticeGap.singlet α β) = (1/2 : ℂ) • (singletRaw α β - singletRaw β α) :=
  (section_at (singlet_alternating α β)).trans ((normal_singlet α β).smul _).fixed

theorem plus_is_singlet : plusLabel = LatticeGap.singlet 1 0 := by
  apply section_lift.faithful
  rw [section_plus,section_singlet,plus_difference]

theorem plus_not_freeNull : plusLabel ∉ freeNull := by
  have e : plusLabel = -LatticeGap.singlet 0 1 := by
    apply section_lift.faithful
    rw [section_plus,map_neg,section_singlet,plus_difference,← smul_neg,neg_sub]
  rw [e]
  intro h
  exact singlet_not_freeNull (by simpa using freeNull.neg_mem h)

theorem plus_nonzero : plusLabel ≠ 0 :=
  fun h => plus_not_freeNull (h.symm ▸ (zero_mem freeNull))

theorem plus_raw_nonzero : plusRaw ≠ 0 := by
  intro h
  apply plus_nonzero
  apply section_lift.faithful
  rw [section_plus,h,map_zero]

end ExactContacts
