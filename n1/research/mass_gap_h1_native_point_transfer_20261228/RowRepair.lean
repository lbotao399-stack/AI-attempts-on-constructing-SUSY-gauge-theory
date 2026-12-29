import D4Bridge.RepairTail
import D4Bridge.SampledRows

/-! Repair all tensor covariance equations with a single projection. The correction belongs to a finite span of exponentially decreasing scalar profiles. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

attribute [local instance] poleAngles_compact
def approximateRows (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (T : PolynomialRows V d m) : Prop :=
  letI := coefficient_finite T
  ∀ p ∈ rowSamples P A P₀ (coefficientSpace T),
    exponentialTail (fun t => rowComparison P A P₀ p (totalRow T t))

theorem approximate_of_exact (cov : EuclideanRows P A T) (P₀ : Separated I V) :
    approximateRows P A P₀ T := by
  intro p _
  refine ⟨0,1,one_pos,?_⟩
  filter_upwards [comparisons_of_rows cov P₀ p] with t ht
  simp [ht]

def remapRows (T : PolynomialRows V d m) (q : Module.End ℂ (MomentRow V d m)) :
    PolynomialRows V d m :=
  { T with coeff := fun j => q (T.coeff j) }

theorem total_remap (T : PolynomialRows V d m) (q : Module.End ℂ (MomentRow V d m))
    (t : ℝ) : totalRow (remapRows T q) t = q (totalRow T t) := by
  simp only [totalRow,remapRows,map_sum,map_smul]

def smallChange (T T' : PolynomialRows V d m) : Prop :=
  (fun t => totalRow T t - totalRow T' t) ∈ decayingSpan (MomentRow V d m)

theorem repair_rows (h : approximateRows P A P₀ T) :
    ∃ q, EuclideanRows P A (remapRows T q) ∧ smallChange T (remapRows T q) := by
  letI := coefficient_finite T
  let L := rowComparison (d := d) P A P₀
  refine ⟨repairMap (coefficientSpace T) L,rows_of_comparisons (P₀ := P₀) ?_,?_⟩
  · intro j p
    have hj : T.coeff j ∈ coefficientSpace T := Submodule.subset_span (Set.mem_range_self j)
    exact (repair_exact L hj).2 p
  · unfold smallChange
    simp only [total_remap]
    exact repair_tail (W := coefficientSpace T) (L := L) (x := totalRow T) h

#print axioms XuGap.NativeSchwartz.approximateRows
#print axioms XuGap.NativeSchwartz.approximate_of_exact
#print axioms XuGap.NativeSchwartz.remapRows
#print axioms XuGap.NativeSchwartz.total_remap
#print axioms XuGap.NativeSchwartz.smallChange
#print axioms XuGap.NativeSchwartz.repair_rows
end XuGap.NativeSchwartz
