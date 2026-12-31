import XuGap.CommonPrimitive
import XuGap.PhysicalInitial
import XuGap.PointAxes
import XuGap.RayRemainder

/-!
# The matched identity on every physical cut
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

variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}

variable {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
  {R : RotationFields V} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
  {g : DottedFrame S (conj u) R.q} {β : PointBoost R.q}

structure AngularStabilizer {p q : Module.End ℂ V} {N : AngularWord P (B × WeylPair)}
    (G : AngularMotion D N (conj u) p q) (β : PointBoost q) (w : Ω) : Prop where
  parity : ∀ b k, β.parity (G.M.field b k) = G.M.field b k
  boost : ∀ t, ∃ (T : Module.End ℂ B) (R R' : Module.End ℂ A),
    (∀ b, D.d (T b) = R (D.d b)) ∧
    (∀ b, D.d (LinearMap.adjoint T b) = R' (D.d b)) ∧ R (D.ev w) = D.ev w ∧
    ∀ b k, β.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (T b) k

variable {M : WilsonWord (H →L[ℂ] H)}

end XuGap
