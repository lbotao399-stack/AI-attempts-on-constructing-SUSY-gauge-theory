import SelectedSector.Compact
import SelectedSector.Correction

/-! Select a finite family consisting entirely of real compact
rotations of the ordered sphere readings. The correction works in
the original canonical coefficient array at each physical radius. -/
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
variable {I : Type} {p : Separated I V} {out : Fin k → V}

abbrev RotationIndex (Λ I : Type) (q : ℕ) :=
  Λ × ℝ × UnitSphere₃ × SlotSpace q × SlotSpace q × I

def tensorRead (out : Fin k → V) (ω : UnitSphere₃) (x y : SlotSpace q) :
    NativeCanonicalCoordinates d q k →ₗ[ℂ] V where
  toFun z := nativeCanonicalSlotTensor out z (sphereInput d ω) x y
  map_add' a b := by simp
  map_smul' c a := by simp

def compactRows (d : ℕ) (W : TensorWindow B₀ q) (R : PointLorentz C B)
    (p : Separated I V) (out : Fin k → V) :
    RotationIndex Λ I q → NativeCanonicalCoordinates d q k →ₗ[ℂ] ℂ
  | (g,t,ω,x,y,i) =>
      let U := adapted W R g
      (p.eval i).comp ((U.spin t).comp (tensorRead out ω x y) -
        tensorRead out (sphereTurn (U.rot t) ω) (U.slots t x) (U.slots t y))

theorem compactRows_iff (z : NativeCanonicalCoordinates d q k) :
    (∀ j, compactRows d W R p out j z = 0) ↔
      CompactTensor W R (nativeCanonicalSlotTensor out z) := by
  constructor
  · intro h g t ω x y
    apply p.detects
    intro i
    have h₀ := h (g,t,ω,x,y,i)
    simp only [compactRows,LinearMap.comp_apply,LinearMap.sub_apply,map_sub] at h₀
    exact sub_eq_zero.mp h₀
  · rintro h ⟨g,t,ω,x,y,i⟩
    simp only [compactRows,LinearMap.comp_apply,LinearMap.sub_apply,tensorRead,
      LinearMap.coe_mk,AddHom.coe_mk,h g t ω x y,sub_self,map_zero]

theorem Correction.covariance (a : Correction (compactRows d W R p out))
    (D : TensorLaw P B₀) (hA : A.act = B₀.axis diagonalRate) (hs : R.act B.central = P.sign)
    (z : NativeCanonicalCoordinates d q k) :
    a.projection z ∈ nativeCovariantCoordinates P A (actualOriginalOrbital944 B d) out W.read :=
  ((compactRows_iff (p:=p) _).mp (a.kernel z)).full D hA hs rfl

theorem Correction.exact (a : Correction (compactRows d W R p out))
    (z : NativeCanonicalCoordinates d q k)
    (h : CompactTensor W R (nativeCanonicalSlotTensor out z)) : a.projection z = z :=
  a.fixed z ((compactRows_iff _).mpr h)

#print axioms XuGap.SelectedSector.RotationIndex
#print axioms XuGap.SelectedSector.tensorRead
#print axioms XuGap.SelectedSector.compactRows
#print axioms XuGap.SelectedSector.compactRows_iff
#print axioms XuGap.SelectedSector.Correction.covariance
#print axioms XuGap.SelectedSector.Correction.exact
end XuGap.SelectedSector
