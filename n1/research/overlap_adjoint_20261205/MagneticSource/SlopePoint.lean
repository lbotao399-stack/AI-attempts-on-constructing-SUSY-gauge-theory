import SlopeDual

/-!
# Uniform evaluation of both graph blocks at every physical site
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n K : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {s : Selection}

abbrev BandSlope (d : Band U B) := Slope (physicalPlus n) (occupied d.F)

theorem band_slope (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) : Nonempty (BandSlope d) :=
  slope_exists (native_pair s g d q).2.2.2.1

omit [NeZero n] in
theorem size_eight (g : ready s B n K) : 8 ≤ n := by
  have e : 32 ≤ n := g.2.2.2.2.2.2.1
  omega

theorem slope_dirac (d : Band U B) (T : BandSlope d) (v : Fields n) :
    ‖bandDirac d.F (T.X v)‖ ≤ ‖v‖ ∧
      ‖bandDirac d.F (LinearMap.adjoint T.X v)‖ ≤ ‖v‖ := by
  have proj := (band_graph d).1
  rw [band_minus d.F _ (T.lower _),band_plus d.F _ (T.dual_plus _),←proj,←proj]
  have a := T.first v
  rw [orthogonalProjection_orthogonal] at a
  exact ⟨a,T.second v⟩

theorem slope_point (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) (v : Fields n) (x : Site n) :
    ‖T.X v x‖ ≤ complementCost D s*‖v‖ ∧
      ‖LinearMap.adjoint T.X v x‖ ≤ complementCost D s*‖v‖ := by
  have a := point_complement (size_eight g) p h g d q
  have b := complementCost_pos p s
  have c : T.X v ∈ (missing d.F)ᗮ :=
    orthogonal_le (show missing d.F ≤ physicalPlus n from inf_le_right) (T.lower v)
  have e := T.dual_target v
  rw [read_range] at e
  exact ⟨(a _ c x).trans (mul_le_mul_of_nonneg_left (slope_dirac d T v).1 b.le),
    (a _ e.1 x).trans (mul_le_mul_of_nonneg_left (slope_dirac d T v).2 b.le)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.band_slope
#print axioms XuGap.MagneticGrid.size_eight
#print axioms XuGap.MagneticGrid.slope_dirac
#print axioms XuGap.MagneticGrid.slope_point
