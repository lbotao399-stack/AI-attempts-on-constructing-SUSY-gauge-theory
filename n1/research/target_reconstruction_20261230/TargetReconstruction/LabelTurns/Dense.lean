import TargetReconstruction.LabelTurns.Nodes
import TargetReconstruction.WardInputs.RealPath

/-!
Use the Cartan curves through the two matrices and the identity theorem.
The adjoint clause becomes holomorphic after conjugating the correlation.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex Ward.Real
open scoped ComplexConjugate
noncomputable section

private def bar : SL2 →* SL2 := SpecialLinearGroup.map (starRingEnd ℂ)

private lemma polyCurve {ι : Type} (p : MvPolynomial ι ℂ) (g : ℂ → ι → ℂ)
    (dg : ∀ i, Differentiable ℂ fun z => g z i) :
    Differentiable ℂ (fun z => p.eval (g z)) ∧
    Differentiable ℂ (fun z => conj (p.eval (fun i => conj (g z i)))) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simpa only [map_add] using! And.intro (hp.1.add hq.1) (hp.2.add hq.2)
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X, starRingEnd_self_apply] using!
      And.intro (hp.1.mul (dg i)) (hp.2.mul (dg i))

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℂ → SL2}

private lemma along (o : Ops V) (ha : Entire a) (hb : Entire b)
    (r : V →ₗ[ℂ] ℂ) (v : V) :
    Differentiable ℂ (fun z => r (o.rot (a z,b z) v)) ∧
    Differentiable ℂ (fun z => conj (r (o.rot (bar (a z),bar (b z)) v))) := by
  obtain ⟨p,hp⟩ := o.polynomial v r
  let g := fun (z : ℂ) (i : Bool × Fin 2 × Fin 2) =>
    if i.1 then (a z).val i.2.1 i.2.2 else (b z).val i.2.1 i.2.2
  have dg : ∀ i, Differentiable ℂ fun z => g z i := by
    rintro ⟨c,i,j⟩
    cases c
    · exact hb i j
    · exact ha i j
  have e (A : SL2) (i j) : (bar A).val i j = conj (A.val i j) := rfl
  simp only [hp, e]
  simpa only [g, apply_ite (⇑(conj : ℂ →+* ℂ))] using polyCurve p g dg

theorem denseNode : DenseNode := by
  intro V _ _ o G _ good A B
  obtain ⟨a, ha, ua, ea⟩ := exists_curve A
  obtain ⟨b, hb, ub, eb⟩ := exists_curve B
  rw [← ea, ← eb]
  constructor
  · intro v hv k i u x hx
    exact zero_at_one _ (along o ha hb ((G k x).toLinearMap u i) v).1
      (fun t => (good _ _ (ua t) (ub t)).1 v hv k i u x hx)
  · intro A' B' e f v k i u x hx
    rw [show A' = bar (b 1) from Subtype.ext e, show B' = bar (a 1) from Subtype.ext f]
    let r := (G k x).toLinearMap u i
    let s : V →ₗ[ℂ] ℂ :=
      { toFun := fun w => conj (r (o.star w))
        map_add' := by intros; simp
        map_smul' := by intros; simp [map_smulₛₗ] }
    have d := (along o ha hb s v).1.fun_sub (along o hb ha r (o.star v)).2
    have eq (z : ℂ) :
        s (o.rot (a z,b z) v) - conj (r (o.rot (bar (b z),bar (a z)) (o.star v))) =
        conj (r (o.star (o.rot (a z,b z) v) - o.rot (bar (b z),bar (a z)) (o.star v))) := by
      rw [map_sub, map_sub]; rfl
    have h := zero_at_one _ d (fun t => by
      rw [eq]
      exact (congrArg (⇑(conj : ℂ →+* ℂ))
        ((good _ _ (ua t) (ub t)).2 (bar (b (t * I))) (bar (a (t * I))) rfl rfl v k i u x hx)).trans (map_zero _))
    rw [eq] at h
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp h

end
end TargetReconstruction.LabelTurns
