import D4Bridge.PolynomialRegions
import XuGap.ActualOddRefinedLocalLimit

/-! The Ward estimate for a local odd polynomial and its adjoint.
The constant multiplying the band error may depend on the polynomial.
The leading coefficient only uses its two vacuum vectors. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {A B : Module.End ℂ S.resolution.smooth}

theorem poly_far (a : LocalPolynomial X.fields O false A) (k : IsCompact O)
    (W : CoreField S.resolution.smooth) (hW : W ∈ X.fields.fields univ) (x : Momentum) :
    ∀ᶠ n : ℕ in atTop, Commute (S.shiftCore (spaceRay n+x) A) W.act := by
  obtain ⟨i,f,hf,_,rfl⟩ := hW
  filter_upwards [actualLocalRow_farApart k hf x] with n hn
  exact (poly_shift a _).spacelike (LocalPolynomial.basic i f hf Subset.rfl) hn

theorem poly_ward_local (w : WardLocality X.fields) {r : ℝ}
    (a : LocalPolynomial X.fields (closedBall 0 r) false A)
    (z : ℂ) (t : Momentum) (x y : Spatial) (hs : 6*r < ‖y-x‖) :
    Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (t+spaceVector x) A))
      (S.shiftCore (t+spaceVector y) A) ∧
    Commute (oddDiff (X.fields.susy.spin z * X.fields.susy.spin z)
      (S.shiftCore (t+spaceVector x) A)) (S.shiftCore (t+spaceVector y) A) := by
  have l := poly_ball a (t+spaceVector x)
  have r' := poly_ball a (t+spaceVector y)
  exact ⟨(poly_diff w z l).spacelike r' (shifted_apart t hs),
    (poly_square w z l).spacelike r' (shifted_apart t hs)⟩

theorem poly_refined (w : WardLocality X.fields) {r E : ℝ}
    {F : CoreField S.resolution.smooth}
    (p : LocalCorePair X.fields (closedBall 0 r) true F) (he : 0 < E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c f {δ : ℝ}, 0 < δ → b-a ≤ δ → f-c ≤ δ →
      ∀ (g : Spatial → ℂ), Continuous g → Integrable g → Integrable (fun x => ‖g x‖^2) →
      ∀ v : H, ‖∫ y, g y • (actualSpatialOdd S F.act y (actualCropCore he a b c f S v) : H)‖^2 ≤
        (‖F.act X.fields.vacuum‖^2 + ‖F.back X.fields.vacuum‖^2 + C*√δ)*‖v‖^2*
          (volume.real (closedBall (0:Spatial) (6*r)) * ∫ x, ‖g x‖^2) := by
  apply actualOdd_refinedLocalLimit X F.act F.back F.formal
    (poly_regular p.1) (poly_regular p.2) he (r:=r)
  · intro d hd c
    exact poly_ward_local w (poly_component p.1 p.2 hd c)
  · intro d hd c
    exact poly_far (poly_component p.1 p.2 hd c) (isCompact_closedBall _ _)
  · intro x y h
    have hs : apart (closedBall (spaceVector x) r) (closedBall (spaceVector y) r) := by
      simpa only [zero_add] using shifted_apart 0 h
    exact eq_neg_iff_add_eq_zero.mp ((poly_ball p.2 _).spacelike (poly_ball p.1 _) hs)

#print axioms XuGap.NativeSchwartz.poly_far
#print axioms XuGap.NativeSchwartz.poly_ward_local
#print axioms XuGap.NativeSchwartz.poly_refined
end XuGap.NativeSchwartz
