import CartanTransport

/-! Exact forward cycles of the signed scalar transport on a Cartan background.
The variable component ranges over the whole coordinate circle once. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem cycle_strand (l : Label) (x : Site N) (j k : Axis) :
    (∑ t : Per N, strand l (Function.update x j t) j k *
      ((Function.update x j t k).val : ℝ)) =
      (N.val : ℝ) * ((fluxM l k j : ℝ) * (x k).val) := by
  by_cases h : k = j
  · subst k
    simp [strand,upperM_zero _ _ _ le_rfl,fluxM]
  simp only [strand,Function.update_of_ne h,wrapX,Function.update_self,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Per,ZMod.card,
    nsmul_eq_mul,fluxM,Int.cast_sub]
  simp [mul_ite,ite_mul]
  ring

def cycleAngle (l : Label) (α : Axis → ℝ) (x : Site N) (j : Axis) : ℝ :=
  α j / 2 + Real.pi / (N.val : ℝ) * ∑ k, (fluxM l k j : ℝ) * (x k).val

theorem cycle_angle (l : Label) (α : Axis → ℝ) (x : Site N) (j : Axis) :
    (∑ t : Per N, angle l α (Function.update x j t,j)) = cycleAngle l α x j := by
  have count : Fintype.card (Per N) = N.val := ZMod.card _
  simp only [angle,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,count,
    nsmul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [cycle_strand]
  rw [← Finset.mul_sum,cycleAngle,strength]
  have hn := nPos N
  field_simp
  ring

theorem cycle_ap (x : Site N) (j : Axis) :
    (∏ t : Per N, seam (anticut N) (Function.update x j t) j) = -1 := by
  simp [seam,anticut]

theorem cycle_phases (f : Per N → ℝ) (c : Slot) :
    (∏ t : Per N, cartanPhase (f t) c) = cartanPhase (∑ t, f t) c := by
  rcases c with ⟨a,b⟩
  fin_cases b <;> simp [cartanPhase,Complex.ofReal_sum,Finset.mul_sum,
    Finset.sum_mul,Complex.exp_sum]
  rw [← Complex.exp_sum,Finset.sum_neg_distrib]

theorem magnetic_cycle (l : Label) (α : Axis → ℝ) (x : Site N) (j : Axis) (c : Slot) :
    (∏ t : Per N, seam (anticut N) (Function.update x j t) j *
      cartanPhase (angle l α (Function.update x j t,j)) c) =
    -cartanPhase (α j / 2 + Real.pi / (N.val : ℝ) *
      ∑ k, (fluxM l k j : ℝ) * (x k).val) c := by
  rw [Finset.prod_mul_distrib,cycle_ap,neg_one_mul,cycle_phases,cycle_angle,cycleAngle]

theorem magnetic_line_cycle (l : Label) (α : Axis → ℝ) (x : Site N) (j : Axis) (c : Slot) :
    (∏ t : Per N, seam (anticut N) (Function.update x j t) j *
      (lineLinks (angle l α) c (Function.update x j t,j)).val 0 0) =
    -cartanPhase (cycleAngle l α x j) c := by
  simpa only [lineLinks,lineLink,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    cycleAngle] using magnetic_cycle l α x j c

theorem neutral_cycle (l : Label) (α : Axis → ℝ) (x : Site N) (j : Axis) :
    (∏ t : Per N, seam (anticut N) (Function.update x j t) j *
      (lineLinks (angle l α) (0,2) (Function.update x j t,j)).val 0 0) = -1 := by
  rw [magnetic_line_cycle,cartanPhase_zero]

#print axioms neutral_cycle
#print axioms cycle_strand
#print axioms cycle_angle
#print axioms cycle_ap
#print axioms cycle_phases
#print axioms magnetic_cycle
#print axioms magnetic_line_cycle
end Actual1655.EvenFlux
