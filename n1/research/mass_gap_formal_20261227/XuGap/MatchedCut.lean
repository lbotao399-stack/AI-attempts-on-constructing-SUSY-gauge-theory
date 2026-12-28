import XuGap.CommonPrimitive
import XuGap.PointAxes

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
  {R : RotationFields V} {A' : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
  {g : DottedFrame S (conj u) R.q} {β : PointBoost R.q} {sh : RotationShell R A' φ I'}
  (h : CollisionDescent K L g u β sh)
  (G : AngularMotion D K.N (conj u) (R.along u) R.q)

structure AngularStabilizer {p q : Module.End ℂ V} {N : AngularWord P (B × WeylPair)}
    (G : AngularMotion D N (conj u) p q) (β : PointBoost q) (w : Ω) : Prop where
  parity : ∀ b k, β.parity (G.M.field b k) = G.M.field b k
  boost : ∀ t, ∃ (T : Module.End ℂ B) (R R' : Module.End ℂ A),
    (∀ b, D.d (T b) = R (D.d b)) ∧
    (∀ b, D.d (LinearMap.adjoint T b) = R' (D.d b)) ∧ R (D.ev w) = D.ev w ∧
    ∀ b k, β.act t (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (T b) k

theorem CollisionDescent.local_field (a : AngularStabilizer G β K.w) (θ : PointAxes C T β) :
    C.HasParity false (h.localB G) ∧
      ∃ f, C.HasParity false f ∧ T.component C 2 (h.localB G) f :=
  θ.combine h.weights (G.point_weights L K.w β a.parity a.boost)

variable {M : WilsonWord (H →L[ℂ] H)}

theorem CollisionDescent.unit_operator (k : RotationSlot F R u z) (hx : x ≠ 0)
    (r : MovingSite F x u z s (F.rayCurrent u) d b)
    (l : C.sharedRay h.U G.U (D.ev K.w) x s u)
    (a : WilsonAlong J n (K.ray (conj u)) (C.logN x s d))
    (y : WilsonAlong J m M (C.logM x s (F.rayCurrent u) d b))
    (ha : C.HasParity false (h.localB G)) (hc : 0 < c) :
    C.lineW x s (F.rayCurrent u) 1 c =
      J.rayAct u c (K.physical C L n (conj u) c) +
        bandAct (Z.spinBandBar c (conj z)) false
          ((C.full (h.localB G) + J.restore m (M.integrated L)) c) +
        J.rayAct u c (C.full (g.higher K.v) c) := by
  rw [r.initial_cut hx hc L a y (l.part L hc),h.local_action G k hc ha,
    K.physical_apply]
  simp only [Pi.add_apply,map_add]
  abel

#print axioms XuGap.CollisionDescent.local_field
#print axioms XuGap.CollisionDescent.unit_operator

end XuGap
