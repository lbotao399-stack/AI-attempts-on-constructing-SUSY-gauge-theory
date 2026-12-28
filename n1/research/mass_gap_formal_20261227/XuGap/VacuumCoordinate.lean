import XuGap.VacuumStrict
import XuGap.PhysicalLift

/-!
# The real tensor coordinate on the physical family of fields
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

/-- Only real approximate identities are needed for the original field identification. -/
def MultipletLabels.Identifies (i : ι) (v : V) : Prop :=
  ∀ n : ℕ, F.smear (a.tests n) false v + F.smear (a.tests n) true v =
    (X.fields.smear i (pointProfile n).test).act

theorem MultipletLabels.coordinate {i : ι} {v : V} (h : a.Identifies i v) :
    a.read v = originOp (X.fields.form i) := by
  funext E
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have hv := X.fields.point_sample i ((S.input E).includeBand x) ((S.input E).includeBand y)
  change ⟪x,(a.block false v E + a.block true v E) y⟫_ℂ =
    ⟪x,physicalPoint _ E 0 y⟫_ℂ
  rw [ContinuousLinearMap.add_apply,inner_add_right,physicalPoint_element]
  apply tendsto_nhds_unique ((a.weak false v E x y).add (a.weak true v E x y))
  refine hv.congr' ?_
  filter_upwards with n
  rw [← h n,LinearMap.add_apply,Submodule.coe_add,inner_add_right]

#print axioms XuGap.MultipletLabels.coordinate

end XuGap
