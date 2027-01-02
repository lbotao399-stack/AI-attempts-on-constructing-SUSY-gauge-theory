import ExactContacts.QuaternionChart

/-!
# Every link is reached at a unit real four-vector, including the antipode
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid Radial

theorem midpoint_square (u : SU2) (h : 0 < scale u (1/2)) :
    Radial.move u (1/2) * Radial.move u (1/2) = u := by
  let v := Radial.move u (1/2)
  have t : v⁻¹ * u = v := by
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (v⁻¹*u) = fundamental v
    rw [fund_mul,fund_inv,show fundamental v = _ from move_matrix h, scaled,star_smul,
      star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc]
    congr 1
    rw [chord,star_add,star_smul,star_smul,star_one,add_mul,smul_mul_assoc,smul_mul_assoc,
      one_mul,fund_unitaryL,add_comm]
    norm_num
  exact (mul_eq_of_eq_inv_mul t.symm)

theorem antipode (u : SU2) (h : ¬ 0 < scale u (1/2)) :
    fundamental u = -1 := by
  have a : ‖(1:Mat2)-fundamental u‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one,fund_norm_one]; norm_num)
  have z : scale u (1/2) = 0 := by
    apply le_antisymm (le_of_not_gt h)
    unfold scale
    nlinarith [norm_nonneg ((1:Mat2)-fundamental u)]
  have v := chord_square u (1/2)
  rw [z,Complex.ofReal_zero,zero_smul,CStarRing.star_mul_self_eq_zero_iff,chord] at v
  push_cast at v
  linear_combination (norm := module) (2:ℂ) • v

theorem step_surjective (u : SU2) :
    ∃ q : Fin 4 → ℝ, radiusSq q = 1 ∧ (∀ i, |q i| ≤ 1) ∧ step q = u := by
  by_cases h : 0 < scale u (1/2)
  · exact ⟨rowFour (Radial.move u (1/2)),row_unit _,row_bound _,
      (step_row _).trans (midpoint_square u h)⟩
  let q : Fin 4 → ℝ := ![0,0,1,0]
  have q₂ : q 2 = 1 := rfl
  have q₃ : q 3 = 0 := rfl
  have e : radiusSq q = 1 := by rw [radiusSq,Fin.sum_univ_four,q₂,q₃]; norm_num [q]
  refine ⟨q,e,fun i => ?_,?_⟩
  · fin_cases i <;> norm_num [q]
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (step q) = fundamental u
  rw [step_matrix _ (by rw [e];norm_num),e,antipode u h]
  unfold row
  rw [q₂,q₃]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q,row,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

end ExactContacts.Fluctuation
