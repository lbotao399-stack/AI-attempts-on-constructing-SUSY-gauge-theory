import IndexTransport.Commutator

/-! A continuous lift of all four independent spin holonomies. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {n : ℕ} [NeZero n]

def phases (θ : Fin 4 → ℝ) (μ : Fin 4) := Complex.exp ((θ μ:ℂ) * Complex.I)

theorem circular (θ : Fin 4 → ℝ) : Circular (phases θ) := by
  intro μ
  rw [Complex.star_def,Complex.conj_mul',phases,Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem angles (z : Fin 4 → ℂ) (p : Circular z) :
    phases (fun i => (z i).arg) = z := by
  funext i
  have e := p i
  rw [Complex.star_def,Complex.conj_mul'] at e
  have q : ‖z i‖^2 = 1 := by exact_mod_cast e
  have b : ‖z i‖ = 1 := by nlinarith [norm_nonneg (z i)]
  simpa only [phases,b,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (z i)

theorem edge_cont (n : ℕ) (μ : Fin 4) :
    Continuous fun θ : Fin 4 → ℝ => boundary n (phases θ μ) μ := by
  apply continuous_matrix
  intro i j
  simp only [boundary,Matrix.diagonal_apply,edge,phases]
  by_cases h : i = j
  · simp only [if_pos h]
    split <;> fun_prop
  · simp only [if_neg h]
    exact continuous_const

theorem h_cont (U : Config n) :
    Continuous fun θ : Fin 4 → ℝ => (rotate U (circular θ)).H := by
  have a (μ : Fin 4) : Continuous fun θ => changed U (phases θ) μ :=
    (edge_cont n μ).mul continuous_const
  unfold WilsonFrame.H WilsonFrame.H0
  refine continuous_const.mul (continuous_const.add (continuous_finset_sum _ ?_))
  intro μ _
  simp only [WilsonFrame.inc, WilsonFrame.lap, WilsonFrame.diff,rotate]
  exact (continuous_const.sub (continuous_const.smul ((a μ).add (a μ).star))).add
    (continuous_const.mul (continuous_const.smul ((a μ).sub (a μ).star)))

end IndexTransport

#print axioms IndexTransport.circular
#print axioms IndexTransport.angles
#print axioms IndexTransport.edge_cont
#print axioms IndexTransport.h_cont
