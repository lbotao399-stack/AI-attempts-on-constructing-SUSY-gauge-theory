import PairObserver.Place

/-! Two observer directions per occupied pair remain unavailable to the entire new low plane. -/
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

include ha

theorem Catalog.hidden_graph
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    (hmargin : t^2*q < (1-ε)*h^2)
    (x : Fine n) (hx : graphLow C (overlap U) (massive U m) I q x)
    (hz : normalized B x = 0) : x = 0 := by
  by_contra h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hmargin
    (sq_pos_of_pos (norm_pos_iff.mpr h)))) ((hg x hz).trans (C.real_energy ha I hi hc x hx))

theorem Catalog.plane
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    (hb : ∀ v, B v = 0 → act (C.U I) v = 0)
    (hmargin : t^2*q < (1-ε)*h^2)
    (S : Submodule ℂ (Fine n))
    (hl : ∀ v ∈ S, graphLow C (overlap U) (massive U m) I q v) :
    finrank ℂ S + 2*I.card ≤ finrank ℂ (LinearMap.range B) := by
  have g := space_cost (toEuclideanLin (C.U I)) (liftOccupied C I) S
    (C.lift_right I hi) hb (fun v hv => (hl v hv).choose_spec.1.1)
    (fun v hv => C.hidden_graph ha hg I hi hc hmargin v (hl v hv))
  simpa only [vec,finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,Nat.mul_comm I.card] using g

theorem Catalog.kinetic_plane
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    (hb : ∀ v, B v = 0 → act (C.U I) v = 0)
    (hmargin : t^2*(m^2+q) < (1-ε)*h^2)
    (S : Submodule ℂ (Fine n)) (hl : ∀ v ∈ S, kineticLow C I q v) :
    finrank ℂ S + 2*I.card ≤ finrank ℂ (LinearMap.range B) :=
  C.plane ha hg I hi hc hb hmargin S (fun v hv => (shift_low ha C I).mp (hl v hv))

#print axioms PairObserver.Catalog.hidden_graph
#print axioms PairObserver.Catalog.plane
#print axioms PairObserver.Catalog.kinetic_plane

end PairObserver
end
