import XuGap.WardResolventTrace
import XuGap.WardGramMoment

/-!
# Continuity through collisions, in matrix entries
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    {A : X → Matrix I I ℂ} {t : ℝ}

theorem solve_continuous (ha : Continuous A) (ht : 0 < t) :
    Continuous fun x => WardGram.resolvent (A x) t := by
  have h : Continuous fun x => smooth (A x) 1 t :=
    ((ha.matrix_conjTranspose.mul ha).pow 1).add continuous_const
  have hi : Continuous fun x => (smooth (A x) 1 t)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_matrix_inv _ _).comp h.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (smooth_det (A x) 1 t ht)
  exact continuous_const.smul hi

theorem penalty_continuous (ha : Continuous A) (ht : 0 < t) (n : ℕ) :
    Continuous fun x => penalty (A x) n t := by
  simp_rw [penalty_trace _ t ht]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  exact (Complex.continuous_re.comp ((solve_continuous ha ht).pow (i+1)).matrix_trace).div_const _

theorem tilted_continuous (ha : Continuous A) (ht : 0 < t) (n : ℕ) :
    Continuous fun x => tilted (A x) n t :=
  (pressure_continuous ha _ _).mul (penalty_continuous ha ht n).neg.rexp

#print axioms XuGap.WardResolvent.solve_continuous
#print axioms XuGap.WardResolvent.penalty_continuous
#print axioms XuGap.WardResolvent.tilted_continuous

end XuGap.WardResolvent
