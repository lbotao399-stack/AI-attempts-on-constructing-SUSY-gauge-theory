import SelectedSector.PolynomialAction
import SelectedSector.WholeTensor
import XuGap.ActualOriginalOrbitalProvider944
import XuGap.NativeOriginalB7CovariantCoordinates947

/-! A kernel of compact scalar tests yields all three original rows.
We use the physical adapted frame for each group element, including
the spatial factor. No faithfulness assumption is made on the group. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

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

def adapted (W : TensorWindow B₀ q) (R : PointLorentz C B) (g : Λ) :=
  W.curve R (B.factors g).frame (B.factors g).fixed (B.factors g).time

def CompactTensor (W : TensorWindow B₀ q) (R : PointLorentz C B)
    (T : ModeInput d →ₗ[ℂ] SlotPairing q V) : Prop :=
  ∀ (g : Λ) (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace q),
    (adapted W R g).spin t (T (sphereInput d ω) x y) =
      T (sphereInput d (sphereTurn ((adapted W R g).rot t) ω))
        ((adapted W R g).slots t x) ((adapted W R g).slots t y)

variable {T : ModeInput d →ₗ[ℂ] SlotPairing q V} (D : TensorLaw P B₀)

include D in
theorem CompactTensor.real (h : CompactTensor W R T)
    (g : Λ) (p : ModeInput d) (a b : V) :
    R.act g (T p (W.read a) (W.read b)) =
      T (modeLift ((actualOriginalOrbital944 B d).T g) p)
        (W.read (R.act g a)) (W.read (R.act g b)) := by
  let l := B.factors g
  have u := continue_tensor T (adapted W R g) (W.read a) (W.read b)
    (fun t ω => h g t ω _ _) (l.rapidity * Complex.I) p
  change l.frame.fieldTurn R B₀ l.fixed (l.rapidity * Complex.I) _ =
    T (modeLift ((cartesianTable d).pull (l.frame.after l.fixed (l.rapidity * Complex.I))) p)
      (W.compress (l.frame.fieldTurn R B₀ l.fixed (l.rapidity * Complex.I)) (W.read a))
      (W.compress (l.frame.fieldTurn R B₀ l.fixed (l.rapidity * Complex.I)) (W.read b)) at u
  rw [l.action D,l.position] at u
  rw [actualOriginalOrbital_read944,W.descend _ (D.central_turn _ g) a,
    W.descend _ (D.central_turn _ g) b]
  exact u

include D in
theorem CompactTensor.full (h : CompactTensor W R T)
    (hA : A.act = B₀.axis diagonalRate) (hs : R.act B.central = P.sign)
    {out : Fin k → V} {z : NativeCanonicalCoordinates d q k}
    (e : T = nativeCanonicalSlotTensor out z) :
    z ∈ nativeCovariantCoordinates P A (actualOriginalOrbital944 B d) out W.read := by
  subst T
  have he := h.real D
  refine ⟨fun p a b => ?_,he,fun a b => ?_⟩
  · have hc : (actualOriginalOrbital944 B d).T B.central = 1 :=
      central_pull B (cartesianTable d)
    simpa only [hs,hc,modeLift_apply,Module.End.one_apply,Prod.mk.eta] using he B.central p a b
  · let K := nativeCanonicalSlotTensor out z (1,0)
    let L := ((K.comp W.read).flip.comp W.read).flip
    change A.act (L a b) = L (A.act a) b + L a (A.act b)
    rw [hA]
    apply intertwiner_derivative D diagonalRate L _ a b
    intro g x y
    have eq := he g (1,0) x y
    rw [modeLift_apply,map_zero] at eq
    exact eq

#print axioms XuGap.SelectedSector.adapted
#print axioms XuGap.SelectedSector.CompactTensor
#print axioms XuGap.SelectedSector.CompactTensor.real
#print axioms XuGap.SelectedSector.CompactTensor.full
end XuGap.SelectedSector
