import XuGap.ReversedCharge

/-!
# Reality of the translation derivative on each positive energy cut
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}
open ContinuousLinearMap
variable {A : LorentzAction S L} {g : L} {z : ℂ} {c : ℝ}

theorem ContinuumSector.moment_self (X : ContinuumSector S L ι) (u : WeylPair) (hc : 0 ≤ c) :
    adjoint (S.rayMoment c u) = S.rayMoment c u := by
  have e := congrArg adjoint (X.spin_bracket u hc)
  rw [map_add,product_adjoint,product_adjoint,X.spin_adjoint,X.bar_adjoint,
    X.spin_bracket u hc,map_smulₛₗ,map_ofNat] at e
  have h := congrArg (fun a : H →L[ℂ] H => (2:ℂ)⁻¹ • a) e.symm
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using h

theorem ContinuumSector.ray_adjoint (X : ContinuumSector S L ι)
    (u : WeylPair) (hc : 0 ≤ c) (B : H →L[ℂ] H) :
    adjoint (S.rayAct u c B) = S.rayAct u c (adjoint B) := by
  simp only [JointSpectrum.rayAct,bandAct_translation,translationAction,
    LinearMap.smul_apply,gradedAction_even,map_smulₛₗ,map_sub,product_adjoint,
    X.moment_self u hc,Complex.conj_I,neg_smul,← smul_neg,neg_sub]

#print axioms XuGap.ContinuumSector.moment_self
#print axioms XuGap.ContinuumSector.ray_adjoint

end XuGap
