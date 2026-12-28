import XuGap.TransverseLine
import XuGap.LaboratoryGap

/-!
# The circle from two dotted columns, common point fields and one laboratory expansion per ray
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

variable {Ω A B I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {x : Spatial} {s one b : V} {u z y : WeylPair} {v : ℂ} {w : Momentum}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
variable [MeasurableSpace Λ] {B₀ : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (M : SpinMultiplet C B₀ R)
    (d : B₀.chargeLaw) (T : CapLift Z.action)
    (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = v)
    (a : ∀ g, M.act g s = s)

def SpinKinematics.collision (C : MultipletChart Z F) (s : V)
    (R : SpinSlots 1 5 →ₗ[ℂ] V) (d : B₀.chargeLaw)
    (w : Momentum) (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) : Prop :=
  let x := (1/2:ℝ) • spatialPart w
  ∀ u, ∀ hu : spinRay u 0 = 1, ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ (E W I' : Type) (_ : AddCommGroup E) (_ : Module ℂ E)
      (_ : AddCommGroup W) (_ : Module ℂ W),
      Nonempty (LaboratoryRay C x s
        (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u)))
        u (spinPartner (conj u)) (SpinKinematics.frame d hu) K L E W I')

omit [FiniteDimensional ℂ A] in
include M d T h k hn hs hz a in
theorem SpinMultiplet.laboratory (hw : w 0 = 0) {n : ℕ}
    (col : let x := (1/2:ℝ) • spatialPart w
           ∀ j, WilsonAlong J n (K.ray (spinUnit j))
             (C.logN x s (F.oneForm (spaceVector x) (spinUnit j))))
    (lab : SpinKinematics.collision C s R d w K L) :
    LaboratoryCircle C s one v w K L n := by
  refine ⟨col,?_⟩
  intro u hu p
  obtain ⟨nz,move⟩ := h.paired ((1/2:ℝ) • spatialPart w) hu (M.curl hu)
  exact ⟨_,_,nz,move,M.transverse d T h k hn hs hz a hu (transverse_half hw p),lab u hu p⟩

#print axioms XuGap.SpinMultiplet.laboratory

end XuGap
