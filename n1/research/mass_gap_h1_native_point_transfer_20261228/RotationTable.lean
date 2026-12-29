import D4Bridge.RotationRule

/-! The same finite list implements the invariant projection on every coefficient. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [AddCommGroup X] [Module ℂ X]
    (R : NeutralRing G E T X)

variable {R} (S : RotationRule R)

def RotationRule.coeff (i : Fin S.n) : ℂ := S.weights i

omit [FiniteDimensional ℂ E] in
theorem RotationRule.total : ∑ i, S.coeff i = 1 := by
  simpa only [RotationRule.coeff,Complex.ofReal_sum,Complex.ofReal_one] using
    congrArg Complex.ofReal S.mass

theorem RotationRule.neutral [MeasurableMul G] (x : E) :
    (∑ i, S.coeff i • R.act (S.nodes i) x) ∈ fixedFields R := by
  simp only [RotationRule.coeff,Complex.coe_smul]
  rw [S.exactMean]
  exact R.invariant x

omit [FiniteDimensional ℂ E] in
theorem fixed_exact (x : E) (h : x ∈ fixedFields R) (hq : R.q x = 0) :
    ∃ y, R.b y = x := R.exactness x h hq

#print axioms XuGap.NativeSchwartz.RotationRule.coeff
#print axioms XuGap.NativeSchwartz.RotationRule.total
#print axioms XuGap.NativeSchwartz.RotationRule.neutral
#print axioms XuGap.NativeSchwartz.fixed_exact
end XuGap.NativeSchwartz
