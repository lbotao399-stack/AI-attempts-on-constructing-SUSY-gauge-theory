import D4Bridge.CurrentStress

/-! The two column constraints and their signs for the native FZ system.
The argument adapts our common-domain stress proof (#1185) to spinEps. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (M : PointMultiplet S V τ)

theorem stress_q_square (i : Fin 2) (x : V) : M.Q i (M.Q i x) = 0 := by
  have h : M.Q i (M.Q i x) + M.Q i (M.Q i x) = 0 := M.fields.QQ i i x
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem stress_b_pair (a b : Fin 2) (x : V) :
    M.bar a (M.bar b x) + M.bar b (M.bar a x) = 0 := by
  apply M.detects
  intro f t
  simp only [map_add,M.hbar,Bool.not_not,map_zero]
  exact S.descent_dotted a b t _

theorem stress_b_square (a : Fin 2) (x : V) : M.bar a (M.bar a x) = 0 := by
  have h := stress_b_pair M a a x
  rw [←two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem stress_q_deriv (i k a : Fin 2) (x : V) :
    M.Q i (M.deriv k a x) = M.deriv k a (M.Q i x) := by
  apply M.detects
  intro f t
  simp only [M.hQ,M.hd,S.undotted_deriv]

theorem stress_b_deriv (b k a : Fin 2) (x : V) :
    M.bar b (M.deriv k a x) = M.deriv k a (M.bar b x) := by
  apply M.detects
  intro f t
  simp only [M.hbar,M.hd,S.dotted_deriv]

theorem stress_dd (i a k b : Fin 2) (x : V) :
    M.deriv i a (M.deriv k b x) = M.deriv k b (M.deriv i a x) := by
  apply M.detects
  intro f t
  simp only [M.hd,S.deriv_pair i a k b]

theorem stress_chiral (a : Fin 2) : M.bar a M.X = 0 := by
  apply M.detects
  intro f t
  cases t <;> simp only [M.hbar,M.hX,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false,map_zero]
  rw [anomaly,map_add,map_smul,map_smul,FZ.dotted_scalar]
  simp only [Superalgebra.dotted,rotatedAction_one,smul_zero,add_zero]

theorem stress_constraint (i a b : Fin 2) :
    M.bar b (M.J i a) - M.bar a (M.J i b) = spinEps a b • M.Q i M.X := by
  fin_cases a <;> fin_cases b <;> norm_num [spinEps]
  · exact M.anomaly_eq i
  · linear_combination (norm := module) -M.anomaly_eq i

theorem stress_conjugate (i k a : Fin 2) :
    M.Q k (M.J i a) - M.Q i (M.J k a) = spinEps i k • M.bar a M.Xstar := by
  fin_cases i <;> fin_cases k <;> norm_num [spinEps]
  · exact M.adj_eq a
  · linear_combination (norm := module) -M.adj_eq a

#print axioms XuGap.NativeSchwartz.stress_q_square
#print axioms XuGap.NativeSchwartz.stress_b_pair
#print axioms XuGap.NativeSchwartz.stress_b_square
#print axioms XuGap.NativeSchwartz.stress_q_deriv
#print axioms XuGap.NativeSchwartz.stress_b_deriv
#print axioms XuGap.NativeSchwartz.stress_dd
#print axioms XuGap.NativeSchwartz.stress_chiral
#print axioms XuGap.NativeSchwartz.stress_constraint
#print axioms XuGap.NativeSchwartz.stress_conjugate
end XuGap.NativeSchwartz
