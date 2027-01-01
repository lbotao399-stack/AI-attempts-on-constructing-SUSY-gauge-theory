import ExactContacts.Radii

/-!
# An isometric realization of the folded distance

Use the vector of distances to all sites. There is no choice of
lifts at a cell boundary.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

theorem radius_zero (x : Site n) : radius x x = 0 := by
  rw [radius,sub_self,← translations_closed.mem_iff_infDist_zero translations_nonempty]
  exact ⟨0,by ext; simp⟩

theorem radius_dist (x y : Site n) : dist (radius x) (radius y) = radius x y := by
  apply le_antisymm
  · refine (Metric.le_infDist translations_nonempty).mpr fun k t =>
      (dist_pi_le_iff dist_nonneg).mpr fun z => ?_
    have c : dist (fraction x - fraction z) (fraction y - fraction z + k) =
        dist (fraction x - fraction y) k := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    have a := Metric.infDist_le_infDist_add_dist
      (s:=translations) (x:=fraction x - fraction z) (y:=fraction y - fraction z + k)
    have b := Metric.infDist_le_infDist_add_dist
      (s:=translations) (x:=fraction y - fraction z + k) (y:=fraction x - fraction z)
    rw [periodic_dist _ _ t,c] at a
    rw [periodic_dist _ _ t,dist_comm,c] at b
    rw [Real.dist_eq,abs_le,radius,radius]
    constructor <;> linarith only [a,b]
  have z := dist_le_pi_dist (radius x) (radius y) y
  rwa [Real.dist_eq,radius_zero,sub_zero,abs_of_nonneg (show 0 ≤ radius x y from Metric.infDist_nonneg)] at z

end ExactContacts.Marked
