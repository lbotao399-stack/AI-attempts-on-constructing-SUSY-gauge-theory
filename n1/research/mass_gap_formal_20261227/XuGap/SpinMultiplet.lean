import XuGap.DottedQuartic

/-!
# A single spin action on the current, charges and exceptional field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}

/-- Lorentz covariance of the point fields in Xu §§3–4 and Appendix B.1.
The normalization at the first spinor fixes the tensor in the curl.
There is no energy estimate, separated product or rotated curl here. -/
structure SpinMultiplet (C : MultipletChart Z F) (B : SpinKinematics Z.action)
    (R : SpinSlots 1 5 →ₗ[ℂ] V) where
  act : Λ →* Module.End ℂ V
  point : ∀ g f, C.contravariant g f (act g f)
  axial : ∀ g x, act g (F.axialState x) = F.axialState (B.row g x)
  left : ∀ g x f, act g (spinEval x F.Q f) = spinEval (B.matrix g x) F.Q (act g f)
  right : ∀ g x f, act g (F.rightHook.q x f) = F.rightHook.q (dottedMap (B.matrix g) x) (act g f)
  base : R (dottedQuartic (spinUnit 0)) = F.Bstar
  quartic : ∀ g u, act g (R (dottedQuartic u)) = R (dottedQuartic (B.matrix g u))
  current_even : ∀ i k, C.HasParity false (F.J i k)
  tensor_even : ∀ X, C.HasParity false (R X)

variable (A : SpinMultiplet C B R)

include A in
theorem SpinMultiplet.vector : C.axialCovariance B := by
  intro g v
  rw [← A.axial]
  exact A.point g _

include A in
theorem SpinMultiplet.tensor : C.quarticCovariance B R := by
  intro g u
  rw [← A.quartic]
  exact A.point g _

theorem SpinMultiplet.exceptional (g : Λ) :
    A.act g F.Bstar = R (dottedQuartic (B.matrix g (spinUnit 0))) := by
  rw [← A.base,A.quartic]

omit [MeasurableSpace Λ] in
theorem PointMultiplet.direction_bracket (F : PointMultiplet Z.fields.susy V τ)
    (x y : WeylPair) (f : V) :
    F.rightHook.q y (spinEval x F.Q f) + spinEval x F.Q (F.rightHook.q y f) =
    (2:ℂ) • F.rightHook.direction f x y := by
  rw [HookFrame.direction_read]
  change F.rightHook.q y (spinEval x F.rightHook.Q f) +
    spinEval x F.rightHook.Q (F.rightHook.q y f) = _
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module)
    x 0 • F.rightHook.polar_bracket y 0 f + x 1 • F.rightHook.polar_bracket y 1 f

theorem SpinMultiplet.derivative (g : Λ) (x y : WeylPair) (f : V) :
    A.act g (F.rightHook.direction f x y) =
      F.rightHook.direction (A.act g f) (B.matrix g x) (dottedMap (B.matrix g) y) := by
  apply smul_right_injective V (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← map_smul,← F.direction_bracket,← F.direction_bracket,map_add,A.right,A.left,
    A.left,A.right]

#print axioms XuGap.SpinMultiplet.vector
#print axioms XuGap.SpinMultiplet.tensor
#print axioms XuGap.SpinMultiplet.exceptional
#print axioms XuGap.PointMultiplet.direction_bracket
#print axioms XuGap.SpinMultiplet.derivative

end XuGap
