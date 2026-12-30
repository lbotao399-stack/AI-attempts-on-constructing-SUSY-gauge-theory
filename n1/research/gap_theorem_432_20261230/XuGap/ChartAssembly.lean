import XuGap.CircleMotion
import XuGap.ConeResolution
import XuGap.HookCartesian
import XuGap.HookPhases
import XuGap.PauliTransfer

/-!
# Reducing the mass gap to the circle and light-cone arguments

All rotations of the current, both charge actions and all translation
derivatives now refer to the original multiplet smears. The tensor
identification is only on compact tests of the physical fields.
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

theorem ContinuumSector.weak_origin (Z : ContinuumSector J Λ ι) (i : ι) (e : ℝ) :
    OriginCompression (J.input e).includeBand (fun f => (Z.fields.smear i f).act)
      (originOp (Z.fields.form i) e) := by
  intro x y
  let u := (J.input e).includeBand x
  let w := (J.input e).includeBand y
  exact ⟨fun t => (Z.fields.form i).read t u w,(Z.fields.form i).continuous _ _,
    (physicalPoint_element _ _ _ _ _).symm,fun f hf => (Z.fields.sample i f hf u w).symm⟩

variable (C : MultipletChart Z F)

def MultipletChart.represents (i : ι) (v : V) : Prop :=
  ∀ f : SpaceTest, HasCompactSupport ⇑f →
    C.readTest false f v + C.readTest true f v = (Z.fields.smear i f).act

theorem MultipletChart.read_origin {i : ι} {v : V} (h : C.represents i v) :
    C.full v = originOp (Z.fields.form i) := by
  funext e
  exact ((C.weak e false v).add (C.weak e true v)).unique (Z.weak_origin i e) h

variable {v : ℂ} {S : ℝ} {O W : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hv : v ≠ 0)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (c : VacuumResolution F Z.jointInterior Z.fields.vacuum C.full μ L)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

end XuGap
