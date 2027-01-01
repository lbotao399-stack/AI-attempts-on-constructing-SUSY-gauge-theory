import TargetReconstruction.FluxInputs.AlgebraAdjoint
import TargetReconstruction.FluxInputs.AlgebraSector
import TargetReconstruction.FluxInputs.AlgebraCurrent
import TargetReconstruction.FluxInputs.AlgebraTransport
import TargetReconstruction.WardInputs.Operator

namespace TargetReconstruction.Flux
open Matrix Complex Paper
noncomputable section
set_option maxHeartbeats 400000

namespace Algebra

variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}

/-- Undo the rotation and the parity factors at the spectator slots. -/
def inputs (o : Ops V) (A B : SL2) (i : Fin k) (w : Fin k → V) (v : V) (n : Fin k) :=
  if n = i then v else o.rot (A,B)⁻¹ (if n < i then o.par (w n) else w n)

/-- The rotated inputs give the desired labels outside the varied slot. -/
theorem inputs_rot (o : Ops V) (A B : SL2) (i : Fin k) (w : Fin k → V) (v : V)
    (D : Module.End ℂ V) :
    hit o D i (o.rot (A,B) ∘ inputs o A B i w v) =
      Function.update w i (D (o.rot (A,B) v)) := by
  have canc (t : V) : o.rot (A,B) (o.rot (A,B)⁻¹ t) = t := by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  funext n
  by_cases e : n = i
  · subst n; simp [hit,inputs]
  · by_cases l : n < i <;>
      simp only [hit,inputs,e,l,if_true,if_false,Function.comp_apply,Function.update_of_ne e,
        canc,TargetReconstruction.Algebra.par_twice]

/-- Rotating after variation applies the rotation directly to the varied slot. -/
theorem rot_inputs (o : Ops V) (A B : SL2) (i : Fin k) (w : Fin k → V) (v : V)
    (D : Module.End ℂ V) :
    (fun n => o.rot (A,B) (hit o D i (inputs o A B i w v) n)) =
      Function.update w i (o.rot (A,B) (D v)) := by
  funext n
  by_cases e : n = i
  · subst n; simp [hit,inputs]
  · have h := congrFun (inputs_rot o A B i w v D) n
    by_cases l : n < i <;>
      simpa only [hit,e,l,if_true,if_false,Function.comp_apply,Function.update_of_ne e,
        Ward.Operator.rot_par] using h

end Algebra

/-- The Euclidean flux identity makes the variation transform as a spinor modulo null labels. -/
theorem rotationNode : RotationNode := by
  intro V _ _ o o' G j δ z y E h b A B ha hb α v k i w q hq
  obtain ⟨R,hr⟩ := Algebra.rotation A B ha hb
  let x := R.symm ∘ q
  have hx : Function.Injective x := R.symm.injective.comp hq
  have e : R ∘ x = q := funext fun n => R.apply_symm_apply (q n)
  let u := Algebra.inputs o A B i w v
  have a := Algebra.rotate_hit (K := Algebra.J j z y) E hx ha hb hr u i α
    (fun μ => Algebra.current_map h A B z y μ α) (δ := δ) b
  have r := E.rotation k A B ha hb x (R ∘ x) hx (fun n => hr (x n)) (hit o (δ α) i u)
  rw [← r] at a
  simp only [u,e,Algebra.rot_inputs,Algebra.inputs_rot] at a
  change (G k q).toLinearMap w i (o.rot (A,B) (δ α v) -
    ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v)) = 0
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero]
  exact a

end
end TargetReconstruction.Flux
