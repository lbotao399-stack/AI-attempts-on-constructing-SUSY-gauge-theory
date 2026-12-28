import XuGap.AlignedBoost

/-!
# One comparison displacement at every rapidity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}
variable (r : RestAxes B u)

theorem transverse_pair (h₀ : x 0 = 0) (h₃ : x 3 = 0) (E : ℝ) (k : Momentum) :
    ⟪jointVector (forwardBoost E k),x⟫_ℝ = ⟪k,x⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_four,Fin.sum_univ_four,h₀,h₃]
  simp only [inner_zero_right,zero_add,add_zero]
  rfl

theorem spatial_of_zero_time (hx : x 0 = 0) : spaceVector (spatialPart x) = x := by
  ext i
  cases i using Fin.cases
  · exact hx.symm
  rfl

theorem RestAxes.fixed (hx : x 0 = 0) (hw : ⟪x,spinRay u⟫_ℝ = 0) (e : GapScale) :
    Z.action.position (r.boost e).g x = r.isom x := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨k,rfl⟩ := (Z.action.onMomenta (r.boost e).g).surjective y
  rw [spinPair_all B]
  have h : Z.action.onMomenta (r.boost e).g k = jointVector (forwardBoost e (r.isom k)) :=
    congrArg jointVector ((r.boost e).map k)
  rw [h,transverse_pair (r.transverse hx hw).1 (r.transverse hx hw).2,r.isom.inner_map_map]

theorem RestAxes.segment {a : Spatial} (h : ⟪spaceVector a,spinRay u⟫_ℝ = 0) (e : GapScale) :
    Z.action.position (r.boost e).g (spaceVector a) =
      spaceVector (spatialPart (r.isom (spaceVector a))) := by
  rw [r.fixed rfl h,spatial_of_zero_time (r.transverse rfl h).1]

#print axioms XuGap.transverse_pair
#print axioms XuGap.spatial_of_zero_time
#print axioms XuGap.RestAxes.fixed
#print axioms XuGap.RestAxes.segment

end XuGap
