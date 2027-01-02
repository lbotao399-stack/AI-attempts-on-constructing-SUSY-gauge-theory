import Su2Fine.Energy

/-! Exact three-site Neumann inequality and tensorization. The leftover square measures the second difference on the three points. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def line (z : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, if i = 2 then 0 else ‖z i - z (i+1)‖^2

theorem line_energy (z : Fin 3 → ℂ) :
    line z = ‖z 0 - z 1‖^2 + ‖z 1 - z 2‖^2 := by
  rw [line,Fin.sum_univ_three]
  exact add_zero _

theorem line_identity (z : Fin 3 → ℂ) :
    ‖∑ i, z i‖^2 + 3 * line z =
      3 * ∑ i, ‖z i‖^2 + ‖z 0 - 2*z 1 + z 2‖^2 := by
  rw [line_energy,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,two_mul]
  ring

variable {I : Type} [Fintype I]

def neumann (E : (I → ℂ) → ℝ) : Prop :=
  ∀ f : I → ℂ, (∑ i, ‖f i‖^2) ≤ ‖∑ i, f i‖^2 / (Fintype.card I:ℝ) + E f

theorem line_bound : neumann line := by
  intro z
  rw [Fintype.card_fin]
  push_cast
  linarith [line_identity z,sq_nonneg ‖z 0 - 2*z 1 + z 2‖]

theorem sum_square (x : I → ℂ) :
    ‖∑ i, x i‖^2 ≤ (Fintype.card I:ℝ) * ∑ i, ‖x i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) (fun i => ‖x i‖)

def nextEnergy (E : (I → ℂ) → ℝ) (z : Fin 3 × I → ℂ) : ℝ :=
  (∑ i, line fun j => z (j,i)) + ∑ j, E fun i => z (j,i)

theorem line_sum (z : Fin 3 × I → ℂ) :
    line (fun j => ∑ i, z (j,i)) ≤
      (Fintype.card I:ℝ) * ∑ i, line (fun j => z (j,i)) := by
  simp only [line_energy,Finset.sum_add_distrib,mul_add,← Finset.sum_sub_distrib]
  exact add_le_add (sum_square _) (sum_square _)

theorem tensor [Nonempty I] {E : (I → ℂ) → ℝ} (h : neumann E) :
    neumann (nextEnergy E) := by
  intro z
  have hf := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h (fun i => z (j,i)))
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hf
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,nextEnergy]
  push_cast
  apply hf.trans
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have hp : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← div_div,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  have hl := line_bound (fun j => ∑ i, z (j,i))
  rw [Fintype.card_fin] at hl
  push_cast at hl
  exact hl.trans (add_le_add le_rfl ((line_sum z).trans_eq (mul_comm _ _)))

end XuGap.Su2Construction.Fine
end
