import SzWords
import SzSpan
import SzLift

/-!
# Recover the lifted matrix element on the original cyclic local core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem local_limit (s : Seed T) (a : Graded T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    {E : T.H → T.U.smooth} (e : Projection T E)
    {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T)
    {Z : T.H →L[ℂ] T.H} (q : LiftFor T E A Z)
    (v : T.U.smooth) (r : v ∈ T.localVectors) (w : T.U.smooth) :
    Tendsto (fun i => ⟪(w : T.H),(atPoint T (X i) A v : T.H)⟫_ℂ) F
      (𝓝 ⟪(w : T.H),Z (v : T.H)⟫_ℂ) := by
  obtain ⟨B,b,rfl⟩ := (vector_iff v).mp r
  rw [lift_action s e q b]
  refine fixed_span A w ?_ B b
  intro m d
  exact moving_span (word T m) w (fun l c => words_limit s a h m d l c w) A p

theorem spatial : SpatialLimit := by
  intro T s a E e A p Z q ι F X t d B b B' _
  have h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop := by
    simpa only [t,abs_zero,sub_zero]
  exact local_limit s a h e p q _ ((vector_iff _).mpr ⟨B,b,rfl⟩) (B' T.Ω)

#print axioms SectorLimit.local_limit
#print axioms SectorLimit.spatial
end SectorLimit
