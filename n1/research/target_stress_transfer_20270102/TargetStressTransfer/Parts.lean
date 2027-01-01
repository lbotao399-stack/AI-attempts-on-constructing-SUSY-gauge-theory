import TargetStressTransfer.Support

/-! Transfer a momentum commutator to the test by real integration by parts. The three integrability requirements are proved separately. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
def diff (μ : Fin 4) (f : GoT.Test) : GoT.Test := ∂_{axis μ} f

theorem ibp (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) (μ : Fin 4) (f : GoT.Test) :
    phase μ • changeBy (momentum U F μ) (average U A f) =
      -average U A (diff μ f) := by
  rw [average_change]
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [smul_apply,neg_apply,inner_smul_right,inner_neg_right,
    average_entry,average_entry,← integral_const_mul]
  have e : (fun x => phase μ * (f x * entry U (changeBy (momentum U F μ) A) v w x)) =
      (fun x => f x * fderiv ℝ (entry U A v w) x (axis μ)) := by
    funext x
    rw [derivative U sp h, mul_left_comm]
  rw [e]
  have d : Integrable (fun x => f x * fderiv ℝ (entry U A v w) x (axis μ)) := by
    rw [← e]
    exact (scalar_integrable U _ _ _ _).const_mul _
  have t : Integrable (fun x => fderiv ℝ f x (axis μ) * entry U A v w x) :=
    scalar_integrable U _ _ _ (diff μ f)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable t d
    (scalar_integrable U _ _ _ _) (fun x _ => (f.hasFDerivAt x).differentiableAt)
    (fun x _ => smooth_entry U sp h v w x)

omit [CompleteSpace H] in
theorem rise_scalar (A X : Op) (c : ℂ) (n : ℕ) :
    rise A n (c • X) = c • rise A n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [rise_succ,rise_succ,show changeBy A (c • X) = c • changeBy A X from by
      rw [changeBy,changeBy,mul_smul_comm,smul_mul_assoc,smul_sub],ih]

theorem iterated (sp : U.SpectrumIn forwardCone) {F : ℝ} {A : Op}
    (h : supported U F A) (μ : Fin 4) (n : ℕ) (f : GoT.Test) :
    ‖rise (momentum U F μ) n (average U A f)‖ =
      ‖average U A ((diff μ)^[n] f)‖ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [rise_succ, Function.iterate_succ_apply, ← ih]
    have t := congrArg (fun X : Op => ‖rise (momentum U F μ) n X‖) (ibp U sp h μ f)
    simp only [← neg_one_smul ℂ (average U A (diff μ f)), rise_scalar, norm_smul, phase_norm,
      one_mul,norm_neg,norm_one] at t
    exact t

end
end TargetStressTransfer

#print axioms TargetStressTransfer.diff
#print axioms TargetStressTransfer.ibp
#print axioms TargetStressTransfer.rise_scalar
#print axioms TargetStressTransfer.iterated
