import PairObserver.Compression
import PairObserver.RealGraph

/-! An exact graph description of small conditioned singular values in the original massless variables. -/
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
variable {x z : vec (Slot n)} {q t : ℝ}

include ha in
theorem second_circle :
    overlap U + (overlap U)ᴴ = (2:ℂ) • ((overlap U)ᴴ * overlap U) := by
  have e : (overlap U)ᴴ * overlap U = overlap U * (overlap U)ᴴ :=
    actual_overlap_normal β U ha
  rw [e, fine_circle ha]

def kineticLow (I : Finset L) (q : ℝ) (x : vec (Slot n)) :=
  ∃ z, compressed (overlap U) (C.U I) x z ∧ ‖z‖^2 ≤ q * ‖x‖^2

theorem positive_graph (I : Finset L)
    (h : compressed (overlap U) (C.U I) x z) :
    constrained (overlap U) (massive U m) (C.U I) x ((m:ℂ) • x + z) := by
  rw [fine_mass]
  exact mass_shift h m

theorem negative_graph (I : Finset L) (y : vec (Slot n))
    (h : constrained (overlap U) (massive U m) (C.U I) x y) :
    compressed (overlap U) (C.U I) x (y - (m:ℂ) • x) := by
  obtain ⟨a,w,b⟩ := h
  refine ⟨a,w,?_⟩
  have e : act (massive U m) x =
      act (overlap U) x + (m:ℂ) • act (1-overlap U) x := by
    rw [fine_mass]
    simp only [act,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [e] at b
  rw [show y - (m:ℂ) • x + act (C.U I)ᴴ w =
     y + act (C.U I)ᴴ w - (m:ℂ) • x by abel]
  rw [eq_sub_of_add_eq b]
  simp only [act,map_sub,map_smul]

include ha

theorem shift_low (I : Finset L) :
    kineticLow C I q x ↔
      graphLow C (overlap U) (massive U m) I (m^2+q) x := by
  constructor
  · rintro ⟨v,a,b⟩
    refine ⟨_,positive_graph C I a,?_⟩
    rw [mass_energy (second_circle ha) a,add_mul]
    exact add_le_add le_rfl b
  rintro ⟨v,a,b⟩
  have h := negative_graph C I _ a
  have e := mass_energy (second_circle ha) h m
  rw [add_sub_cancel] at e
  refine ⟨_,h,?_⟩
  rw [e,add_mul] at b
  exact le_of_add_le_add_left b

theorem compressed_bound (I : Finset L) (hp : 0 < p I)
    (hc : C.price I ≤ t) (h : compressed (overlap U) (C.U I) x z) :
    ‖act (overlap U) x‖^2 ≤ t^2 * (m^2 * ‖x‖^2 + ‖z‖^2) := by
  have e := Catalog.real_kinetic ha C I hp hc _ _ (positive_graph C I h)
  rwa [mass_energy (second_circle ha) h] at e

#print axioms PairObserver.second_circle
#print axioms PairObserver.kineticLow
#print axioms PairObserver.positive_graph
#print axioms PairObserver.negative_graph
#print axioms PairObserver.shift_low
#print axioms PairObserver.compressed_bound

end PairObserver
end
