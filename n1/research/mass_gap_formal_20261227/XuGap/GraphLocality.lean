import XuGap.GraphTime

/-!
# Locality of the variation and anticommutation with no intermediate projection
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D}

variable [CompleteSpace H]

/-- The unspecialized locality statements for a bounded even operator,
a remote generating field and its field variation, and a translation
derivative. No locality of the charge variation of A is included. -/
structure RemoteSmears (N Γ Q A B : Module.End ℂ D) : Prop where
  generators : ∃ fields : Set (Module.End ℂ D), LocalCore fields B ∧
    ∀ F ∈ fields, SmoothSmear N F ∧ Commute A F ∧ ∃ p : Bool,
      (Γ * F = if p then -(F * Γ) else F * Γ) ∧ Commute A (gradedAction Q p F)
  derivative : Commute (gradedAction (Q*Q) false A) B

theorem OddChargeCore.remote (q : OddChargeCore N Γ Q) (h : HermitianCore A)
    (g : SmoothContraction N A) (e : Commute Γ A) (l : Commute Γ B)
    (f : RemoteSmears N Γ Q A B) : Commute (gradedAction Q false A) B := by
  obtain ⟨fields,b,k⟩ := f.generators
  refine twist_cancel ((q.regular g).locality q.energy (q.skew h e) ?_ b) l q.invol
  intro F hf
  obtain ⟨v,a,p,z,w⟩ := k F hf
  exact ⟨v,twist_commutes p a w z⟩

theorem OddChargeCore.anti (q : OddChargeCore N Γ Q) (h : HermitianCore A)
    (g : SmoothContraction N A) (e : Commute Γ A) (l : Commute Γ B)
    (f : RemoteSmears N Γ Q A B) :
    gradedAction Q false A * gradedAction Q false B +
      gradedAction Q false B * gradedAction Q false A = 0 :=
  second_jacobi (q.remote h g e l f) f.derivative

theorem OddChargeCore.pair (q : OddChargeCore N Γ Q) (h : HermitianCore A)
    (k : HermitianCore B) (g : SmoothContraction N A) (e : Commute Γ A)
    (l : Commute Γ B) (f : RemoteSmears N Γ Q A B) (x : D) :
    ⟪gradedAction Q false A x,gradedAction Q false B x⟫_ℂ +
      ⟪gradedAction Q false B x,gradedAction Q false A x⟫_ℂ = 0 := by
  rw [q.charge.variation h,q.charge.variation k,← neg_add,← inner_add_right,
    ← Module.End.mul_apply,← Module.End.mul_apply,← LinearMap.add_apply,
    q.anti h g e l f,LinearMap.zero_apply,inner_zero_right,neg_zero]

#print axioms XuGap.OddChargeCore.remote
#print axioms XuGap.OddChargeCore.anti
#print axioms XuGap.OddChargeCore.pair

end XuGap
