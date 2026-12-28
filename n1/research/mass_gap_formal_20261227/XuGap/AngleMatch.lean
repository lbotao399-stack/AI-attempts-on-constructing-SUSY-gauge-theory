import XuGap.ProbeDisplacement
import XuGap.AngularColumn

/-!
# Transfer of the angular displacement to the local coefficients

The matrix is obtained by testing the vector field before
expansion. No linear choice of asymptotic remainder is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (tr : AngularTranslation ρ G F L)
variable (N : TestExpansion P₀ (A.angularN L F s))
    (U : TestExpansion P₀ (A.current L s (F.rayCurrent u)))
    (M : TestExpansion P₀ (A.angularM L Y s u))

def AngleModes.column : AngularColumn P₀ E where
  N := N.word
  test := A.gradient L F s
  reads f k z := Eventually.of_forall fun _ => A.column_read (z := z) f k

include p₀ src hu tr in
def ProbeWard.motion : AngularMotion A.expansion (A.column N).N (conj u)
    (F.nullD u) (F.rightHook.q (oppositeColumn u)) where
  U := U.word
  M := M.word
  T := (p₀.light u).move
  Q := (p₀.charge (oppositeColumn u)).move
  hp := (p₀.light u).one
  hq := (p₀.charge (oppositeColumn u)).one
  motion := p₀.displacement A Y src hu tr

include p₀ src hu tr in
theorem ProbeWard.local_displacement (c : FinitePart) (ω : UnitSphere₃) :
    U.word.part c (A.eval ω) =
      F.nullD u ((A.column N).N.linear c (A.eval ω) (A.column N).test
        (A.column N).reads (conj u)) +
      F.rightHook.q (oppositeColumn u) (M.word.part c (A.eval ω)) := by
  have h := (p₀.motion A Y src hu tr N U M).displacement c ω
    (A.column N).test (A.column N).reads
  rw [AngularMotion.primitive,A.lift] at h
  exact h

#print axioms XuGap.ProbeWard.local_displacement

end XuGap
