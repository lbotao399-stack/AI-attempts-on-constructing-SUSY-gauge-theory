import MassLift.Tiled
import MassLift.Filled
import MassLift.Many

/-! Independence of the two leaves from the specified scalar change. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {z : Scalar}
open LatticeDag.FieldNodes

/-- The grid is the first spacing of the actual trajectory. No claim at
the microscopic spacing, on the seam, or for a shifted auxiliary law is used. -/
theorem volume_of_local (ha : 0 < D.a₀)
    (u : testLinear D.z) (v : testLinear z)
    (a : ScalarTranslation D) (a' : ScalarTranslation (reset D z))
    (b : ScalarCentred D) (b' : ScalarCentred (reset D z)) :
    VolumeChange D z := by
  intro A hA
  obtain ⟨K,r,hK,h⟩ := local_price hA b b'
  have ht : 0 < cutBound ha r := cut_pos ha r
  refine ⟨(6 / D.a₀)^4 * (cutBound ha r * K),r, by positivity,?_⟩
  filter_upwards [a,a',h,tr.side_lim.eventually (eventually_ge_atTop (4*D.a₀+2))]
    with i hi hi' hb hi0 δ hδ
  let M := latticeSize D.a₀ (tr.side i)
  let S := (tiles M).image (offset M)
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hm : 2 * D.a₀ ≤ tr.side i / 2 - d := by linarith [min_le_right δ 1]
  have hs : D.a₀ ≤ tr.side i := by linarith
  filter_upwards [hb,returned_all hA (show followsGrid D i from hi) hd S,
    returned_all (D := reset D z) hA (show followsGrid (reset D z) i from hi') hd S] with N hu h1 h2
  by_cases nv : vac (massless tr) i N = 0
  · refine ⟨0,fun e => (e nv).elim,?_⟩
    intro V _ f _ _
    simp only [Pi.zero_apply, LinearMap.zero_apply, norm_zero]
    positivity
  · let E : Rates := rate v i N - rate u i N
    have e (V : Label) (f : Test) : E V f = z i N V f - D.z i N V f := rfl
    refine ⟨E,fun _ V f => by rw [e]; ring,?_⟩
    intro V hV f hin hf
    have hin' : Inside tr i d [(V,f)] := by
      intro p hp x hx j
      exact (hin p hp x hx j).trans (sub_le_sub_left (min_le_left _ _) _)
    exact tile_budget ha hs hm hd hK hf hin' (e V) (hu nv V hV) (h1 V hV) (h2 V hV)

/-- Both implications keep the exact quantifiers in the two definitions. -/
theorem scalar_invariance (g : Grid D)
    (u : testLinear D.z) (v : testLinear z)
    (a : ScalarTranslation D) (a' : ScalarTranslation (reset D z))
    (b : ScalarCentred D) (b' : ScalarCentred (reset D z)) :
    (FilledCells D ↔ FilledCells (reset D z)) ∧
    (ManyFields D ↔ ManyFields (reset D z)) := by
  have f := volume_of_local g.pos u v a a' b b'
  have t := volume_of_local (D := reset D z) (z := D.z) g.pos v u a' a b' b
  have gg : Grid (reset D z) := ⟨g.pos,g.sites,g.cells⟩
  exact ⟨⟨fun h => change_filled g h f,fun h => change_filled (D := reset D z) (z := D.z) gg h t⟩,
    ⟨fun h => change_many h f,fun h => change_many (D := reset D z) (z := D.z) h t⟩⟩

#print axioms MassLift.volume_of_local
#print axioms MassLift.scalar_invariance

end MassLift
end
