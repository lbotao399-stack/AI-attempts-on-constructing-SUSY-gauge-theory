import XuGap.MatchedCut
import XuGap.DottedProducts
import XuGap.SegmentPrimitive
import XuGap.PhysicalCircle

/-!
# Unit matching from collision descent, the OPE and covariance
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

theorem CollisionDescent.matched (hx : x ≠ 0)
    (k : RotationSlot F R u z) (r : MovingSite F x u z s (F.rayCurrent u) d b)
    (a : AngularStabilizer G β K.w)
    (l : C.sharedRay h.U G.U (D.ev K.w) x s u)
    (y : WilsonAlong J n (K.ray (conj u)) (C.logN x s d))
    (T : SegmentTurn C x u s (F.rayCurrent u) d b)
    (θ : PointAxes C T.frame β)
    {M N : WilsonWord (H →L[ℂ] H)} {i : ℕ}
    (j : WilsonAlong J m M (C.logM x s (F.rayCurrent u) d b))
    (k' : WilsonAlong J i N (C.logM T.y T.f T.A T.D T.B))
    (p : ∀ j, C.dottedTerm j (g.act (S.component j K.v))) :
    Nonempty (PhysicalMatch C x s u z (K.physical C L n)) := by
  obtain ⟨hp,e⟩ := h.local_field G a θ
  obtain ⟨q⟩ := T.close L hx j k' e
  exact ⟨⟨_,_,q,g.odd_terms K.v p,
    fun _ hc => h.unit_operator G k hx r l y j hp hc⟩⟩

#print axioms XuGap.CollisionDescent.matched

end XuGap
