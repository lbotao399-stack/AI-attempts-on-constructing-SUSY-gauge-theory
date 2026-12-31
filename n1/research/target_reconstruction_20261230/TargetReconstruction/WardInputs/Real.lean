import TargetReconstruction.WardInputs.RealTube
import TargetReconstruction.WardInputs.RealPath
import TargetReconstruction.TargetLabels.Wightman

namespace TargetReconstruction.Ward
open Matrix Complex Paper
open scoped SchwartzMap InnerProductSpace
noncomputable section

namespace Real

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {δ : Fin 2 → V →ₗ[ℂ] V} {a b : ℂ → SL2}

/-- Evaluating a polynomial on entire functions gives an entire function. -/
theorem eval_entire {ι : Type} (p : MvPolynomial ι ℂ) (g : ℂ → ι → ℂ)
    (dg : ∀ i, Differentiable ℂ fun z => g z i) :
    Differentiable ℂ fun z => p.eval (g z) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using! hp.mul (dg i)

/-- Every linear functional of a rotated label is entire along the two curves. -/
theorem rot_entire (o : Ops V) (ha : Entire a) (hb : Entire b) (r : V →ₗ[ℂ] ℂ) (v : V) :
    Differentiable ℂ fun z => r (o.rot (a z, b z) v) := by
  obtain ⟨p, hp⟩ := o.polynomial v r
  simp only [hp]
  apply eval_entire
  rintro ⟨c, i, j⟩
  cases c
  · exact hb i j
  · exact ha i j

/-- The difference in the rotation law is entire after applying any linear functional. -/
theorem difference_entire (o : Ops V) (δ : Fin 2 → V →ₗ[ℂ] V) (ha : Entire a) (hb : Entire b)
    (r : V →ₗ[ℂ] ℂ) (α : Fin 2) (v : V) :
    Differentiable ℂ fun z => r (o.rot (a z, b z) (δ α v) -
      ∑ β, ((a z)⁻¹).val α β • δ β (o.rot (a z, b z) v)) := by
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  refine (rot_entire o ha hb r (δ α v)).sub (Differentiable.fun_sum fun β _ => ?_)
  exact (ha.inv α β).mul (rot_entire o ha hb (r.comp (δ β)) v)

/-- The rotation law modulo null labels holds on the full product of special linear groups. -/
theorem rotation_null (h : WardLaws o G δ) (A B : SL2) (α : Fin 2) (v : V) :
    IsNull G (o.rot (A,B) (δ α v) - ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v)) := by
  intro k i w y hy
  obtain ⟨a, ha, ua, ea⟩ := exists_curve A
  obtain ⟨b, hb, ub, eb⟩ := exists_curve B
  rw [← ea, ← eb]
  exact zero_at_one _ (difference_entire o δ ha hb ((G k y).toLinearMap w i) α v)
    (fun t => h.rotation _ _ (ua t) (ub t) α v k i w y hy)

end Real

/-- The Euclidean Ward identity implies vanishing of the varied vacuum expectations. -/
theorem realWardNode : RealWardNode := by
  intro V _ _ o G T W C D h w Ω hΩ
  obtain ⟨k, p, rfl⟩ : ∃ (k : ℕ) (p : Fin k → V × Test), w = List.ofFn p :=
    ⟨_, _, (List.ofFn_get w).symm⟩
  let u := fun i => (p i).1
  let f := fun i => (p i).2
  have hz := Real.tube_sum W C (Real.varied o D u) (h k u)
  have e : Ω = ⟨T.vacuum, W.vacuum_mem⟩ := Subtype.ext hΩ
  rw [Real.vary_sum o D u f, e, Submodule.coe_sum, inner_sum]
  exact Real.boundary_sum W _ f hz

/-- Analytic continuation of unitary covariance gives the Lorentz transformation of the fields. -/
theorem realRotationNode : RealRotationNode := by
  intro V _ _ o G T W null δ h A B _ α v f
  apply LinearMap.ext
  intro ψ
  have hz := LinearMap.congr_fun (null _ (Real.rotation_null h A B α v) f) ψ
  change W.labelMap f ψ (o.rot (A,B) (δ α v) -
    ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v)) = 0 at hz
  simp only [map_sub, map_sum, map_smul, sub_eq_zero] at hz
  rw [LinearMap.sum_apply]
  exact hz

end
end TargetReconstruction.Ward
