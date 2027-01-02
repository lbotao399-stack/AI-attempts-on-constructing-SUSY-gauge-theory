import SelectedSector.Compact
import SelectedSector.ReturnTensor

/-! The compact row condition equals a statement entirely on
the real Lorentz group. In the reverse direction the frame is held
fixed and rapidity varies over the whole real line. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2700000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
attribute [local instance] sphere_compact angularHilbert_finite
variable {d q k : ℕ} {W : TensorWindow B₀ q}
    {A : PointRotation (F.rightHook.q (spinUnit 1))}

def PhysicalCovariance (a : Λ →* Module.End ℂ V) (X : Λ → CartMatrix)
    (W : TensorWindow B₀ q) (T : ModeInput d →ₗ[ℂ] SlotPairing q V) : Prop :=
  ∀ g p x y, a g (T p x y) =
    T (modeLift ((cartesianTable d).pull (X g)) p) (W.compress (a g) x) (W.compress (a g) y)

variable {T : ModeInput d →ₗ[ℂ] SlotPairing q V} (D : TensorLaw P B₀)

include D in
theorem compact_iff_physical :
    CompactTensor W R T ↔ PhysicalCovariance R.act Z.action.positionEntry W T := by
  constructor
  · intro h g p x y
    have e := h.real D g p (W.restore x) (W.restore y)
    rw [W.descend _ (D.central_turn _ g),W.descend _ (D.central_turn _ g),
      W.read_restore,W.read_restore,actualOriginalOrbital_read944] at e
    exact e
  · intro h g t ω x y
    apply return_tensor T (adapted W R g) x y _ t ω
    intro s p
    let l := B.factors g
    change l.frame.fieldTurn R B₀ l.fixed (s * Complex.I) _ =
      T (modeLift ((cartesianTable d).pull (l.frame.after l.fixed (s * Complex.I))) p)
        (W.compress (l.frame.fieldTurn R B₀ l.fixed (s * Complex.I)) x)
        (W.compress (l.frame.fieldTurn R B₀ l.fixed (s * Complex.I)) y)
    rw [D.field_end,l.frame.after_boost]
    exact h _ _ _ _

#print axioms XuGap.SelectedSector.PhysicalCovariance
#print axioms XuGap.SelectedSector.compact_iff_physical
end XuGap.SelectedSector
