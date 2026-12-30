import SelectedSector.WholeTensor

/-! Continue back from all real rapidities. This identity is for a
finite tensor, so no continuation of sharp point operators occurs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

attribute [local instance] sphere_compact angularHilbert_finite

theorem imaginary_axis {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ t : ℝ, f (t * Complex.I) = g (t * Complex.I)) :
    f = g := by
  have hd : Differentiable ℂ (fun z : ℂ => z * Complex.I) :=
    differentiable_id.mul_const _
  have e := entire_real_axis (hf.comp hd) (hg.comp hd) h
  funext z
  simpa only [Function.comp_apply,div_mul_cancel₀ _ Complex.I_ne_zero] using
    congrFun e (z / Complex.I)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d m : ℕ}
    (T : ModeInput d →ₗ[ℂ] SlotPairing m V) (U : TensorCurve V m) (x y : SlotSpace m)

theorem return_tensor (h : ∀ (t : ℝ) (p : ModeInput d),
    U.spin (t * Complex.I) (T p x y) =
      T (modeLift ((cartesianTable d).pull (U.xyz (t * Complex.I))) p)
        (U.slots (t * Complex.I) x) (U.slots (t * Complex.I) y))
    (t : ℝ) (ω : UnitSphere₃) :
    U.spin t (T (sphereInput d ω) x y) =
      T (sphereInput d (sphereTurn (U.rot t) ω)) (U.slots t x) (U.slots t y) := by
  apply output_ext
  intro l
  have e := imaginary_axis (U.output (T (sphereInput d ω) x y) l)
    (analytic_tensor T l (U.input x) (U.input y) (modeInput_analytic (sphereInput d ω) U.position))
  have a := congrFun (e (fun s => congrArg l (h s (sphereInput d ω)))) (t:ℂ)
  simpa only [U.realTurn,sphereInput_turn] using a

#print axioms XuGap.SelectedSector.imaginary_axis
#print axioms XuGap.SelectedSector.return_tensor
end XuGap.SelectedSector
