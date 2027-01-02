import XuGap.WindowCurve
import XuGap.TensorCurve

/-! Continue the whole ordered coefficient tensor at a fixed logarithmic
radius. This step neither separates the radial coefficient functions
nor continues the Hilbert space operators. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

attribute [local instance] sphere_compact angularHilbert_finite
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d q k : ℕ}

variable (T : ModeInput d →ₗ[ℂ] SlotPairing q V)

theorem tensor_evaluation (p : ModeInput d) (l : V →ₗ[ℂ] ℂ) (x y : SlotSpace q) :
    l (T p x y) = ∑ i, ∑ j, x i * (y j *
      (l.comp ((T.flip (slotUnit i)).flip (slotUnit j))) p) := by
  rw [slotPairs_self]
  simp only [slotPairs,map_sum,map_smul,smul_eq_mul]
  rfl

theorem analytic_tensor (l : V →ₗ[ℂ] ℂ) {x y : ℂ → SlotSpace q} {p : ℂ → ModeInput d}
    (hx : ∀ i, Differentiable ℂ (fun z => x z i))
    (hy : ∀ i, Differentiable ℂ (fun z => y z i)) (hp : Differentiable ℂ p) :
    Differentiable ℂ (fun z => l (T (p z) (x z) (y z))) := by
  simp_rw [tensor_evaluation]
  refine Differentiable.sum fun i _ => Differentiable.sum fun j _ =>
    (hx i).mul ((hy j).mul ?_)
  exact (l.comp ((T.flip (slotUnit i)).flip (slotUnit j))).toContinuousLinearMap.differentiable.comp hp

variable (U : TensorCurve V q) (x y : SlotSpace q)
    (h : ∀ (t : ℝ) (ω : UnitSphere₃), U.spin t (T (sphereInput d ω) x y) =
      T (sphereInput d (sphereTurn (U.rot t) ω)) (U.slots t x) (U.slots t y))

include h in
theorem compact_mode (t : ℝ) (p : ModeInput d) :
    U.spin t (T p x y) =
      T (modeLift ((cartesianTable d).pull (U.xyz t)) p) (U.slots t x) (U.slots t y) := by
  rw [U.realTurn]
  let a := (U.spin t).comp ((T.flip x).flip y)
  let b := ((T.flip (U.slots t x)).flip (U.slots t y)).comp
    (modeLift ((cartesianTable d).pull (wickMatrix (U.rot t))))
  suffices a = b from LinearMap.congr_fun this p
  apply sphereInput_ext
  intro ω
  simp only [a,b,LinearMap.comp_apply,LinearMap.flip_apply,sphereInput_turn,h]

include h in
theorem continue_tensor (z : ℂ) (p : ModeInput d) :
    U.spin z (T p x y) =
      T (modeLift ((cartesianTable d).pull (U.xyz z)) p) (U.slots z x) (U.slots z y) := by
  apply output_ext
  intro l
  have e := entire_real_axis (U.output (T p x y) l)
    (analytic_tensor T l (U.input x) (U.input y) (modeInput_analytic p U.position))
  exact congrFun (e (fun t => congrArg l (compact_mode T U x y h t p))) z

#print axioms XuGap.SelectedSector.tensor_evaluation
#print axioms XuGap.SelectedSector.analytic_tensor
#print axioms XuGap.SelectedSector.compact_mode
#print axioms XuGap.SelectedSector.continue_tensor
end XuGap.SelectedSector
