import XuGap.PairScalar

/-!
# A bilinear map for two point fields

Linearity here concerns the full equal-time product as a function
of its two operands. Both projections of the product are external.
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

include d f in
theorem FieldApprox.summable (hs : 6*(r+b.rOut) < ‖y-x‖) :
    PairSummable S e (S.atSite e x D) (S.atSite e y F) := by
  let m := max d.k f.k
  let C := max d.K f.K
  obtain ⟨u,W,h⟩ := pairCost_exists S m b ((d.growth 0).nonneg.trans (le_max_left _ f.K))
  let A (n : ℕ) : PolynomialPair S e m C b :=
    X.spaced e (d.radius n) (f.radius n) hs
      ((d.growth n).enlarge (le_max_left _ _) (le_max_left _ _))
      ((f.growth n).enlarge (le_max_right _ _) (le_max_right _ _))
  exact fun j => (h.band (D := S.atSite e x D) (F := S.atSite e y F) (l := atTop)
    A (d.placed_limit x) (f.placed_limit y) j).2.1

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def pairLift (A : U →ₗ[ℂ] ℝ → H →L[ℂ] H) (B : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (h : ∀ u v, PairSummable S e (A u) (B v)) :
    U →ₗ[ℂ] V →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun u := {
    toFun v := pairSlice S e (A u) (B v)
    map_add' x y := by rw [map_add]; exact ((h u x).add_right (h u y)).2
    map_smul' c x := by rw [map_smul]; exact ((h u x).scale_right c).2
  }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change pairSlice S e (A (x+y)) (B v) = _
    rw [map_add]
    exact ((h x v).add_left (h y v)).2
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    change pairSlice S e (A (c • x)) (B v) = _
    rw [map_smul]
    exact ((h x v).scale_left c).2

def JointSpectrum.atLocation (S : JointSpectrum H) (e : GapScale) (x : Spatial) :
    (ℝ → H →L[ℂ] H) →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun := S.atSite e x
  map_add' _ _ := by funext; simp only [JointSpectrum.atSite,Pi.add_apply,map_add]
  map_smul' _ _ := by
    funext
    simp only [JointSpectrum.atSite,Pi.smul_apply,map_smul,RingHom.id_apply]

#print axioms XuGap.FieldApprox.summable

end XuGap
