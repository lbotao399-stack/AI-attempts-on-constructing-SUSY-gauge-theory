import OddOrbit
import GoT.Lib.Point

/-!
# Translation averaging in sets absorbing every finite collection of offsets
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set Filter Topology

def Thick (U : Set E4) : Prop :=
  ∃ d : E4, ∀ x : E4, ∀ᶠ t : ℝ in atTop, t • d + x ∈ U

theorem hull_shift (T : Theory) (u : T.H) (U : Set E4) (hu : Thick U)
    (z : T.H) (hz : z ∈ convexHull ℝ (Set.range fun y => T.U.trans y u)) :
    ∃ y, T.U.trans y z ∈ convexHull ℝ ((fun x => T.U.trans x u) '' U) := by
  obtain ⟨d,hd⟩ := hu
  let K := convexHull ℝ ((fun x => T.U.trans x u) '' U)
  let S := {v : T.H | ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) v ∈ K}
  have c : Convex ℝ S := by
    intro a ha b hb r s hr hs hrs
    change ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) a ∈ K at ha
    change ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) b ∈ K at hb
    change ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) (r • a + s • b) ∈ K
    filter_upwards [ha,hb] with t ht kt
    let A := (T.U.trans (t • d)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    change A (r • a + s • b) ∈ K
    rw [map_add, map_smul, map_smul]
    exact convex_convexHull ℝ _ ht kt hr hs hrs
  have i : Set.range (fun x => T.U.trans x u) ⊆ S := by
    rintro _ ⟨x,rfl⟩
    change ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) (T.U.trans x u) ∈ K
    filter_upwards [hd x] with t ht
    exact subset_convexHull ℝ _ ⟨t • d + x, ht, T.U.trans_add _ _ _⟩
  have h : ∀ᶠ t : ℝ in atTop, T.U.trans (t • d) z ∈ K := convexHull_min i c hz
  obtain ⟨t,p⟩ := h.exists
  exact ⟨_,p⟩

theorem average (T : Theory) (u : T.H) (U : Set E4) (hu : Thick U)
    (hz : ∀ w : T.H, (∀ y, T.U.trans y w = w) → ⟪w, u⟫_ℂ = 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ v ∈ convexHull ℝ ((fun x => T.U.trans x u) '' U), ‖v‖ < ε := by
  obtain ⟨z,hz,h⟩ := Metric.mem_closure_iff.mp (small_orbit T u hz) ε pos
  obtain ⟨y,k⟩ := hull_shift T u U hu z hz
  exact ⟨_,k,by simpa only [LinearIsometryEquiv.norm_map, dist_zero_left] using h⟩

#print axioms OddLocal.Thick
#print axioms OddLocal.hull_shift
#print axioms OddLocal.average
end OddLocal
