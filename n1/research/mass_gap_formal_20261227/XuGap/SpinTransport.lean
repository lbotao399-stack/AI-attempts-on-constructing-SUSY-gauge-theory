import XuGap.TensorCircle
import XuGap.TensorCurve
import XuGap.SlotAction

/-!
# Real Euclidean covariance suffices for the full continued table

Specify the spin matrices independently of the radial basis and of
the Wilson coefficients. For each fixed Lorentz element choose a
complex rotation path ending at its prescribed tensor and position
matrices. The circle is the normalized real left Cartan subgroup.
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
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
variable {d : ℕ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (hu : spinRay u 0 = 1)
variable {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable (U₀ : TensorReadout P W m)
variable (T : PolynomialRows V d m)

structure SpinTransport (U₀ : TensorReadout P W m) where
  path : Λ → TensorCurve V m
  endpoint : Λ → ℂ
  position : ∀ g, (path g).xyz (endpoint g) = Z.action.positionEntry g
  slots : ∀ g, (path g).slots (endpoint g) = U₀.rep g
  spin : ∀ g, (path g).spin (endpoint g) = R.act g
  circle : TensorCircle W.act U₀.left

variable {T U₀} (H₀ : SpinTransport U₀)

structure RealCovariance (H₀ : SpinTransport U₀) (T : PolynomialRows V d m) : Prop where
  grade : T.respects (LinearIsometryEquiv.refl ℝ Momentum) P.sign U₀.sign
  paths : ∀ g, (H₀.path g).covariant T
  circle : H₀.circle.covariant T

variable {H₀}

theorem RealCovariance.slots (c : RealCovariance H₀ T) :
    SlotAction U₀ T.table (cartesianTable d) where
  parity := PolynomialRows.parity c.grade
  group g j p i k := by
    have e := (H₀.path g).continue_row (c.paths g) (H₀.endpoint g) j p i k
    rw [H₀.spin,H₀.slots,H₀.position] at e
    exact e
  left := H₀.circle.derive c.circle

#print axioms XuGap.RealCovariance.slots

end XuGap
