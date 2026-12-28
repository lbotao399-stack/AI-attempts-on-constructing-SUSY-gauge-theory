import XuGap.RegularSlice

/-!
# A uniform cutoff bound from one lower bound on site separation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {p q : Bool} {D Y : ℝ → H →L[ℂ] H} {r : ℝ}

theorem FieldApprox.margin (a : FieldApprox X e r p D) (b : FieldApprox X e r q Y)
    (ha : CoherentSlice S e D) (hb : CoherentSlice S e Y) (hr : 0 < r) :
    ∃ k K, ∀ x y : Spatial, 12*r < ‖y-x‖ →
      CoherentSlice S e (S.atPair e x y D Y) ∧ SliceGrowth (S.atPair e x y D Y) k K := by
  let d : RegularSlice X e r p D a.k a.K := ⟨a,ha,Eventually.of_forall a.growth⟩
  let f : RegularSlice X e r q Y b.k b.K := ⟨b,hb,Eventually.of_forall b.growth⟩
  let w : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  obtain ⟨k,K,g⟩ := pairCost_exists S (max a.k b.k) w (a.poly.nonneg.trans (le_max_left a.K b.K))
  refine ⟨k,K,fun x y hs => ?_⟩
  have hm : 6*(r+w.rOut) < ‖y-x‖ := by change 6*(r+r) < _; linarith
  let R := (r+‖x‖) + (r+‖y‖)
  have hx : r+‖x‖ ≤ R := le_add_of_nonneg_right (by positivity)
  have hy : r+‖y‖ ≤ R := le_add_of_nonneg_left (by positivity)
  let v := (d.promote (le_max_left _ _) (le_max_left _ _)).product g
    (f.promote (le_max_right _ _) (le_max_right _ _)) hm hx hy
  exact ⟨v.compatible,v.growth⟩

#print axioms XuGap.FieldApprox.margin

end XuGap
