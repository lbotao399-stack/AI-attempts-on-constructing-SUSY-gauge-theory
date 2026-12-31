import ChargeLimit.CutoffOdd

/-! The actual plaquette field is alternating already on each
configuration, without a small-spacing expansion or regularity
assumption. The two-dimensional determinant-one identity is essential. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
variable {N : ℕ+}

lemma inverse_adjugate (U : SU2) : (U⁻¹).val = U.val.adjugate := by
  have hu : (U⁻¹).val * U.val = 1 := congrArg Subtype.val (inv_mul_cancel U)
  have hd := (mem_specialUnitaryGroup_iff.mp U.property).2
  have hv : U.val * U.val.adjugate = 1 := by rw [mul_adjugate,hd,one_smul]
  exact (inv_eq_left_inv hu).symm.trans (inv_eq_right_inv hv)

lemma pauli_inverse (U : SU2) (a : Fin 3) :
    trace (pauli a * (U⁻¹).val) = -trace (pauli a * U.val) := by
  rw [inverse_adjugate,adjugate_fin_two]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases a <;> simp [pauli] <;> ring

lemma plaquette_reverse (U : GaugeField N) (x : Lattice N) (i j : Fin 4) :
    plaquette U x i j = (plaquette U x j i)⁻¹ := by
  simp only [plaquette,_root_.mul_inv_rev,inv_inv]

theorem fieldStrength_reverse (U : GaugeField (N*2)) (x : Lattice N) (i j : Fin 4)
    (a : Fin 3) : fieldStrength U x i j a = -fieldStrength U x j i a := by
  unfold fieldStrength
  rw [plaquette_reverse U _ i j,pauli_inverse,neg_div]

theorem lattice_reverse (U : GaugeField (N*2)) (x : Lattice N) (i j α : Fin 4) :
    latticeField x U (.strength i j α) = -latticeField x U (.strength j i α) := by
  simp only [latticeField,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [fieldStrength_reverse U _ i j,neg_smul]

theorem lattice_diagonal (U : GaugeField (N*2)) (x : Lattice N) (i α : Fin 4) :
    latticeField x U (.strength i i α) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have he := fieldStrength_reverse U x i i a
  have hz : fieldStrength U x i i a = 0 := by
    apply (mul_eq_zero.mp (show (2:ℂ) * fieldStrength U x i i a = 0 by
      rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)).resolve_left (by norm_num)
  rw [hz,zero_smul]

end ChargeLimit.Finite
