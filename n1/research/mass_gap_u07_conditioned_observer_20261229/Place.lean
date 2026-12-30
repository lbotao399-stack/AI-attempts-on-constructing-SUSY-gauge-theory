import PairObserver.Seen

/-! An occupied row has its own right inverse. No lower singular value is required for counting dimensions. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}
open Module VacuumRank

def liftOccupied (I : Finset L) : vec (↥I × Fin 2) →ₗ[ℂ] Fine n :=
  toEuclideanLin (centered U m * (C.U I)ᴴ * C.J I)

theorem Catalog.lift_right (I : Finset L) (hp : 0 < p I) (v : vec (↥I × Fin 2)) :
    act (C.U I) (liftOccupied C I v) = v := by
  obtain ⟨s⟩ := C.old I hp
  change act (C.U I) (act _ v) = v
  rw [← compose, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [show C.U I * centered U m * (C.U I)ᴴ * C.J I = 1 from s.right, unit_act]

omit [NeZero n] in
theorem space_cost {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (A : Fine n →ₗ[ℂ] Y) (T : Y →ₗ[ℂ] Fine n)
    (S : Submodule ℂ (Fine n)) (ht : ∀ v, A (T v) = v)
    (hb : ∀ v, B v = 0 → A v = 0) (hc : ∀ v ∈ S, A v = 0)
    (hv : ∀ v ∈ S, normalized B v = 0 → v = 0) :
    finrank ℂ S + finrank ℂ Y ≤ finrank ℂ (LinearMap.range B) := by
  let D := B.rangeRestrict.comp (S.subtype.coprod T)
  have h : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ g
    have e : B ((x:Fine n) + T y) = 0 := congrArg Subtype.val g
    have u := hb _ e
    rw [map_add,hc x x.property,ht,zero_add] at u
    subst y
    rw [map_zero,add_zero] at e
    exact Prod.ext (Subtype.ext (hv x x.property ((normalized_zero_iff B _).mpr e))) rfl
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective h

#print axioms PairObserver.liftOccupied
#print axioms PairObserver.Catalog.lift_right
#print axioms PairObserver.space_cost

end PairObserver
end
