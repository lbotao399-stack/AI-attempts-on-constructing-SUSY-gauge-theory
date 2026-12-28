import XuGap.ScalarVariation
import XuGap.BothCircles

/-!
# From the uncentered covariant segment to all the physical circles

Pick a transverse spatial axis for each normalized ray to prove the
scalar estimate. The full-circle argument then uses this same estimate
on any segment, independently of that first choice.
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


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}

structure SegmentMatch (C : MultipletChart Z F) (s : V) (w : Momentum) where
  x : Spatial
  nonzero : x ≠ 0
  vector : spaceVector x = (1/2:ℝ) • w
  K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H
  data : ∀ u, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ z b, spinRay (conj z) 0 = 1 ∧ b ∈ C.curlSpace ∧
      MovingSite F x u z s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
      Nonempty (SegmentTurn C x u s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b) ∧
      Nonempty (PhysicalMatch C x s u z K)

def SegmentMatches (C : MultipletChart Z F) (s : V) :=
  ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → Nonempty (SegmentMatch C s w)

theorem SegmentMatches.scalar (a : ScalarSource C s l)
    (A : CapLift Z.action) (r : SegmentMatches C s) :
    LowComponent C false (C.scalarFluctuation s l) 2 := by
  refine MultipletChart.scalar_estimate A a.fluctuation_even a.fluctuation_mean ?_
  intro u hu
  obtain ⟨w,hw,ht,k⟩ := spatial_normal u
  obtain ⟨m⟩ := r w hw ht
  obtain ⟨z,b,hz,_,p,⟨L⟩,_⟩ := m.data _ hu k
  exact ⟨L.scalar_frame hz (a.center_motion p)⟩

theorem SegmentMatches.physical (a : ScalarSource C s l)
    (A : CapLift Z.action) (Jv : C.axialVector) (r : SegmentMatches C s) :
    PhysicalCircles C (C.mean s) := by
  have d := r.scalar a A
  intro w hw ht
  obtain ⟨m⟩ := r w hw ht
  refine ⟨m.x,m.nonzero,m.vector,s,C.scalarFluctuation s l,a.fluctuation_even.1,
    a.fluctuation_center,m.K,?_⟩
  intro u hu k
  obtain ⟨z,b,hz,hb,p,⟨L⟩,f⟩ := m.data _ hu k
  exact ⟨z,b,hz,a.center_motion p,⟨L.fluctuation a.fluctuation_invariant
    (Jv.low A d hb _ _)⟩,f⟩

#print axioms XuGap.SegmentMatches.scalar
#print axioms XuGap.SegmentMatches.physical

end XuGap
