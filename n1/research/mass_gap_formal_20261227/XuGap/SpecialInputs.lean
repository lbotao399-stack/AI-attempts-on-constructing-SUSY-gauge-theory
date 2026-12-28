import XuGap.OrientedSite
import XuGap.RayInputs

/-!
# Common scalar, special descent and angular collision inputs

The finite part is the same on the full velocity space.
The polarization enters only after choosing the angular expansion.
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
variable {Ω A W I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {D : AngularExpansion Ω A W} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
  {w₀ : Momentum} {l : V}

structure SpecialInputs (C : MultipletChart Z F) (B : SpinKinematics Z.action)
    (s : V) (w₀ : Momentum) (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) where
  x : Spatial
  nonzero : x ≠ 0
  vector : spaceVector x = (1/2:ℝ) • w₀
  n : ℕ
  along : ∀ y, WilsonAlong J n (K.ray y) (C.logN x s (F.oneForm (spaceVector x) y))
  data : ∀ u, spinRay u 0 = 1 → ⟪w₀,spinRay u⟫_ℝ = 0 →
    ∃ o : OrientedSite C B x s u,
      RayInputsAvailable C x s o.primitive u (oppositeColumn u) K L

def SpecialInputs.realize (h : SpecialInputs C B s w₀ K L) (a : ScalarSource C s l) :
    OrientedSegment C B s w₀ where
  x := h.x
  nonzero := h.nonzero
  vector := h.vector
  K := K.physical C L h.n
  data u hu hw := by
    obtain ⟨o,b⟩ := h.data u hu hw
    exact ⟨⟨o⟩,b.realize h.nonzero (o.motion a) (h.along _)⟩

theorem SpecialInputs.oriented (a : ScalarSource C s l)
    (r : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ K : UnitGradient D S P (H →L[ℂ] H), Nonempty (SpecialInputs C B s w K L)) :
    OrientedSegments C B s := by
  intro w hw ht
  obtain ⟨_,⟨o⟩⟩ := r w hw ht
  exact ⟨o.realize a⟩

#print axioms XuGap.SpecialInputs.oriented

end XuGap
