import ChargeLimit.WardSquare

/-! Every number used for the squared norm depends only on
strictly ordered two-point readings. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
variable {D E : Data}

theorem divergence_agrees (h : Agrees D E (k+1)) (C : Coefficients) (α : Fin 4)
    (l : Fin k → Paper.Field) {g : 𝓢(Points (k+1),ℂ)} (hg : TimeOrdered g) :
    divergenceTest D C α l g = divergenceTest E C α l g := by
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ =>
    congrArg (C μ α b * ·) (h _ _ (diff_supported hg _))

theorem evaluate_agrees (h : Agrees D E (k+1)) (C : Coefficients) (α : Fin 4)
    (l : Fin k → Paper.Field) (u : Input (k+1)) :
    evaluate C α l u D = evaluate C α l u E := by
  have he : nodes C α l u D = nodes C α l u E := by
    funext m n
    rw [nodes,nodes,divergence_agrees h _ _ _ (u.ordered m n)]
  unfold evaluate height
  rw [he]

theorem square_agrees (h : Agrees D E 2) (z y : ℂ) (α : Fin 4)
    {f : Test} (hf : HasCompactSupport (⇑f)) :
    square D z y α hf = square E z y α hf := by
  simp only [square,pairing,amplitude,evaluate_agrees (k:=1) h]

end ChargeLimit.LatticeWard
