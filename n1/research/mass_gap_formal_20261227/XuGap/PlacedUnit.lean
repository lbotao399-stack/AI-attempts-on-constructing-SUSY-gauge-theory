import XuGap.ChartPair

/-!
# Inserting the unit into a separated product

Placing a unit polynomial at either site leaves its partner unchanged.
This is checked on the common smooth domain, before removing any
of the intermediate energy cutoffs.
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

omit [CompleteSpace H] in
theorem JointSpectrum.placed_identity (S : JointSpectrum H) (e : GapScale) (x : Spatial) :
    (S.coreUnit.placed e x).act = 1 := by
  apply LinearMap.ext
  intro u
  simp only [CoreField.placed,CoreSymmetry.map,coreUnit,LinearEquiv.conj_apply_apply,
    Module.End.one_apply,LinearEquiv.apply_symm_apply]

theorem CoreField.placed_right (A : CoreField S.resolution.smooth) (e : GapScale)
    (x : Spatial) (c : ℝ) :
    (A.product (S.coreUnit.placed e x)).corner e c = A.corner e c := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  simp only [CoreField.corner_value,product,S.placed_identity,mul_one,one_mul]

theorem CoreField.placed_left (A : CoreField S.resolution.smooth) (e : GapScale)
    (x : Spatial) (c : ℝ) :
    ((S.coreUnit.placed e x).product A).corner e c = A.corner e c := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  simp only [CoreField.corner_value,product,S.placed_identity,mul_one,one_mul]

theorem FieldApprox.site_limit (h : CoherentSlice S e D) (x : Spatial)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => ((d.A n).placed e x).corner e c) atTop
      (𝓝 (S.atSite e x D c)) := by
  simp_rw [CoreField.placed_corner]
  exact ((S.transport ((e:ℝ)⁻¹ • spaceVector x)).continuous.tendsto _).comp (d.real_limit h hc)

#print axioms XuGap.JointSpectrum.placed_identity
#print axioms XuGap.CoreField.placed_right
#print axioms XuGap.CoreField.placed_left
#print axioms XuGap.FieldApprox.site_limit

end XuGap
