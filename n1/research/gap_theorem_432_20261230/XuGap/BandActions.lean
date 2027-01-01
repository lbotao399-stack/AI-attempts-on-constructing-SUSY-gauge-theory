import XuGap.GradedVariation
import XuGap.ShellDerivative

/-!
# The two bounded variations on a compressed and translated field

Compression preserves both orders in the mixed identity since the
charges and their adjoints preserve the band. Work in the spin
frame of the chosen null direction.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem descentPhase_norm : ‖descentPhase‖ = 1 := by
  simp [descentPhase,Complex.norm_exp]

theorem rotated_norm (Q X : H →L[ℂ] H) (p : Bool) :
    ‖rotatedAction Q p X‖ ≤ 2*‖Q‖*‖X‖ := by
  rw [rotatedAction,LinearMap.smul_apply,norm_smul,descentPhase_norm,one_mul]
  cases p
  · rw [gradedAction_even]
    exact (norm_sub_le _ _).trans (by linarith [norm_mul_le Q X,norm_mul_le X Q])
  · rw [gradedAction_odd]
    exact (norm_add_le _ _).trans (by linarith [norm_mul_le Q X,norm_mul_le X Q])

def bandAct (Q : H →L[ℂ] H) (p : Bool) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (rotatedAction Q p).mkContinuous (2*‖Q‖) fun X => rotated_norm Q X p

variable {A : Momentum → H →L[ℂ] H} {P Q V : H →L[ℂ] H}

theorem RegularBand.act (a : RegularBand A) (Q : H →L[ℂ] H) (p : Bool) :
    RegularBand (fun x => bandAct Q p (A x)) := by
  obtain ⟨M,h⟩ := a.bdd
  exact ⟨(bandAct Q p).continuous.comp a.cont,2*‖Q‖*M,fun x =>
    (rotated_norm Q (A x) p).trans (mul_le_mul_of_nonneg_left (h x) (by positivity))⟩

theorem bandAct_mixed (hm : Q * V + V * Q = (2:ℂ) • P) (X : H →L[ℂ] H) :
    bandAct Q true (bandAct V false X) + bandAct V true (bandAct Q false X) =
      (2:ℂ) • translationAction P X := by
  change rotatedAction Q (!false) (rotatedAction V false X) +
    rotatedAction V (!false) (rotatedAction Q false X) = _
  rw [rotatedAction_pair,hm,translationAction,translationAction,LinearMap.smul_apply,
    LinearMap.smul_apply,gradedAction_scalar,smul_comm]

theorem RegularBand.derivative (a : RegularBand A)
    (hm : Q * V + V * Q = (2:ℂ) • P) :
    RegularBand (fun x => translationAction P (A x)) := by
  let F := fun x => bandAct Q true (bandAct V false (A x))
  let G := fun x => bandAct V true (bandAct Q false (A x))
  have b : RegularBand F := (a.act V false).act Q true
  have c : RegularBand G := (a.act Q false).act V true
  obtain ⟨M,h⟩ := b.bdd
  obtain ⟨N,j⟩ := c.bdd
  have e : (fun x => translationAction P (A x)) =
      fun x => (2:ℂ)⁻¹ • (F x + G x) := by
    funext x
    unfold F G
    rw [bandAct_mixed hm,inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)]
  rw [e]
  have hs : Continuous fun x => F x + G x := b.cont.add c.cont
  refine ⟨hs.const_smul (2:ℂ)⁻¹, ‖(2:ℂ)⁻¹‖*(M+N), fun x => ?_⟩
  refine (norm_smul (2:ℂ)⁻¹ (F x+G x)).trans_le ?_
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h x) (j x))) (norm_nonneg _)

variable [CompleteSpace H]

theorem RegularBand.read_act (a : RegularBand A) (Q : H →L[ℂ] H) (p : Bool)
    (g : 𝓢(Momentum, ℂ)) (τ : ℝ) :
    shellRead g τ (fun x => bandAct Q p (A x)) = bandAct Q p (shellRead g τ A) := by
  unfold shellRead
  rw [← (bandAct Q p).integral_comp_comm (a.integrable (inverseKernel g) τ)]
  simp only [map_smul]

theorem RegularBand.read_mixed (a : RegularBand A) (hm : Q * V + V * Q = (2:ℂ) • P)
    (g : 𝓢(Momentum, ℂ)) (τ : ℝ) :
    (2:ℂ) • shellRead g τ (fun x => translationAction P (A x)) =
      bandAct Q true (shellRead g τ (fun x => bandAct V false (A x))) +
      bandAct V true (shellRead g τ (fun x => bandAct Q false (A x))) := by
  rw [← (a.act V false).read_act,← (a.act Q false).read_act]
  unfold shellRead
  rw [← integral_add (((a.act V false).act Q true).integrable (inverseKernel g) τ)
    (((a.act Q false).act V true).integrable (inverseKernel g) τ),← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← smul_add,bandAct_mixed hm,smul_comm]

end XuGap
