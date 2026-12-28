import XuGap.DottedColumns
import XuGap.PhysicalGap

/-!
# One scalar and two fixed dotted columns on a circle

The chosen gradient, the energy power and the finite part precede all
choices of ray. The complementary spinor, curl component, frame,
rotation and angular witnesses, and the even Wilson word with its
own exponent may vary from ray to ray.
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

def LaboratoryCircle (C : MultipletChart Z F) (s one : V) (v : ℂ) (w : Momentum)
    (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) (n : ℕ) : Prop :=
  let x := (1/2:ℝ) • spatialPart w
  (∀ j, WilsonAlong J n (K.ray (spinUnit j))
    (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧
  ∀ u, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ z b, spinRay (conj z) 0 = 1 ∧
      MovingSite F x u z s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
      ∃ (r : LineFrame C x u (s-v • one) (F.rayCurrent u)
        (F.oneForm (spaceVector x) (conj u)) b)
        (E W I' : Type) (_ : AddCommGroup E) (_ : Module ℂ E)
        (_ : AddCommGroup W) (_ : Module ℂ W),
        Nonempty (LaboratoryRay C x s b u z r.frame K L E W I')

variable (k : ScalarIdentity F one) (h : C.normalizedUnit one)
    (hs : SingleParity F false s) {n : ℕ}

omit [FiniteDimensional ℂ A] in
include k h hs in
theorem LaboratoryCircle.inputs (a : LaboratoryCircle C s one v w K L n)
    (hw : ‖w‖ = 1) (ht : w 0 = 0) :
    Nonempty (CircleInputs C v w K L) := by
  have hx := spatialPart_half_ne_zero ht hw
  have hf : SingleParity F false (s-v • one) := by
    intro t
    rw [map_sub,map_smul,hs t,k.even t,smul_zero,sub_zero]
  refine ⟨⟨_,hx,spaceVector_half ht,s,_,hf,C.fluctuation k v h,n,
    K.two_columns hx a.1,?_⟩⟩
  intro u hu he
  obtain ⟨z,b,hz,d,r,E,W,I',aE,mE,aW,mW,⟨g⟩⟩ := a.2 u hu he
  exact ⟨z,b,hz,d,d.fluctuation k v,⟨r⟩,g.complete r k h hx⟩

include k h hs in
theorem LaboratoryCircle.gradient (a : LaboratoryCircle C s one v w K L n)
    (hw : ‖w‖ = 1) (ht : w 0 = 0) (T : CapLift Z.action) {δ : ℝ} :
    Z.shell.RootedGradient δ C.primary v w := by
  obtain ⟨g⟩ := a.inputs k h hs hw ht
  exact g.primary T

#print axioms XuGap.LaboratoryCircle.inputs
#print axioms XuGap.LaboratoryCircle.gradient

end XuGap
