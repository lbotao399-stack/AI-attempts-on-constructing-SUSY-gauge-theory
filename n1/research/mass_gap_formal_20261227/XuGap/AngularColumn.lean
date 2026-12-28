import XuGap.GradientBasis
import XuGap.SpacelikeTrace

/-!
# Joining a linear Euclidean gradient to two physical basis rays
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}
variable (X : ChiralProduct P W s l Φ L)
variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {ω : UnitSphere₃}
variable (Y : SpecialTensor R) (T : CapLift Z.action) (a₁ : LeftCurrent W)

structure AngularColumn (P₀ : Separated I V) (E₂ : Type) where
  N : AngularWord P₀ (E₂ × WeylPair)
  test : E₂ → I → ℝ → WeylPair →ₗ[ℂ] ℂ
  reads : ∀ b i z, N.test (b,z) i =ᶠ[atTop] fun t => test b i t z

variable (K : AngularColumn P₀ E₂) (w₀ : GradientBasis C x s)

def AngularColumn.pair (hx : x ≠ 0) : GradientOPE C s x P₀ E₂ where
  N := K.N
  matrix := K.test
  test := K.reads
  order := w₀.order
  ray := w₀.family
  lin := w₀.pencil
  hlin z t _ := w₀.field z t
  along := w₀.along hx

structure AngularSheet (X : ChiralProduct P W s l Φ L) (h : R.Weights)
    (Δ : AngularExpansion UnitSphere₃ E₁ E₂) (ω : UnitSphere₃)
    (K : AngularColumn P₀ E₂) (r : RestAxes B u) where
  mean : MeanWard F u Φ
  coeff : X.mean.reads mean
  angular : AngularMotion Δ K.N (conj u) (F.nullD u) (F.rightHook.q (oppositeColumn u))
  stabilizer : AngularStabilizer angular (r.pointBoost P h) ω
  trace : SpacelikeTrace C (halfSite ω) s u (fun t =>
    X.mean.coeff t (F.rayCurrent u) + angular.U.localSum (Δ.ev ω) t)

variable {K X h r}

def AngularSheet.ray (b : AngularSheet X h Δ ω K r) (ht : ω.val 0 = 0)
    (v : GradientBasis C (halfSite ω) s) :
    AngularRay X h Δ ω (K.pair v (halfSite_ne ht)) r where
  mean := b.mean
  coeff := b.coeff
  angular := b.angular
  stabilizer := b.stabilizer
  shared := b.trace.shared b.angular.U b.coeff

omit [MeasurableSpace Λ] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [FiniteDimensional ℂ E₂] in
theorem AngularColumn.pair_apply (hx : x ≠ 0) (U : AngularColumn P₀ E₂) :
    (U.pair w₀ hx).N = U.N := rfl

#print axioms XuGap.AngularColumn.pair_apply

end XuGap
