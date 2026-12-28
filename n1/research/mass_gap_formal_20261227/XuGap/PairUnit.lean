import XuGap.PlacedUnit

/-!
# Unit law for the canonical pair on all positive energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
  {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X e r p D) (f : FieldApprox X e r q F)

theorem FieldApprox.pair_limit (hs : 6*(r+b.rOut) < ‖y-x‖) (c : ℝ) :
    Tendsto (fun n => (((d.A n).placed e x).product ((f.A n).placed e y)).corner e c)
      atTop (𝓝 (S.atPair e x y D F c)) := by
  let m := max d.k f.k
  let C := max d.K f.K
  obtain ⟨u,W,h⟩ := pairCost_exists S m b ((d.growth 0).nonneg.trans (le_max_left _ f.K))
  let A (n : ℕ) : PolynomialPair S e m C b :=
    X.spaced e (d.radius n) (f.radius n) hs
      ((d.growth n).enlarge (le_max_left _ _) (le_max_left _ _))
      ((f.growth n).enlarge (le_max_right _ _) (le_max_right _ _))
  exact h.corner_limit (D := S.atSite e x D) (F := S.atSite e y F) (l := atTop)
    A (d.placed_limit x) (f.placed_limit y) c

include d in
theorem FieldApprox.unit_right (h : CoherentSlice S e D) (hs : 6*(r+b.rOut) < ‖y-x‖)
    {c : ℝ} (hc : 0 < c) :
    S.atPair e x y D (S.unitSlice e) c = S.atSite e x D c := by
  have hp := d.pair_limit (.unit X e r) hs c
  simp only [FieldApprox.unit,CoreField.placed_right] at hp
  exact tendsto_nhds_unique hp (d.site_limit h x hc)

include d in
theorem FieldApprox.unit_left (h : CoherentSlice S e D) (hs : 6*(r+b.rOut) < ‖y-x‖)
    {c : ℝ} (hc : 0 < c) :
    S.atPair e x y (S.unitSlice e) D c = S.atSite e y D c := by
  have hp := (FieldApprox.unit X e r).pair_limit d hs c
  simp only [FieldApprox.unit,CoreField.placed_left] at hp
  exact tendsto_nhds_unique hp (d.site_limit h y hc)

#print axioms XuGap.FieldApprox.pair_limit
#print axioms XuGap.FieldApprox.unit_right
#print axioms XuGap.FieldApprox.unit_left

end XuGap
