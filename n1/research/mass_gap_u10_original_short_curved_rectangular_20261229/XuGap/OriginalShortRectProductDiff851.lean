import XuGap.OriginalShortRectRestrict851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped Matrix
open Matrix
variable {X I J K:Type} [PseudoMetricSpace X] [Fintype I] [Fintype J] [Fintype K]
 (xi:I→X)(xj:J→X)(xk:K→X)(ρ:ℝ)(hρ:0≤ρ)
 (A A0:Matrix I J ℂ)(B B0:Matrix J K ℂ)
 (a b da db:ℝ)(ha:0≤a)(hb:0≤b)(hda:0≤da)(hdb:0≤db)
 (hA0:originalShortWeightedRows851 xi xj ρ A0 a)(hB:originalShortWeightedRows851 xj xk ρ B b)
 (hDA:originalShortWeightedRows851 xi xj ρ (A-A0) da)(hDB:originalShortWeightedRows851 xj xk ρ (B-B0) db)
include hρ ha hb hda hdb hA0 hB hDA hDB in
/-- Actual ordered rectangular product changes one factor at a time;
weighted costs remain in the same fixed physical row units. -/
theorem originalShortRectProductDiff851:
    originalShortWeightedRows851 xi xk ρ (A*B-A0*B0) (da*b+a*db):=by
  have he:A*B-A0*B0=(A-A0)*B+A0*(B-B0):=by rw [Matrix.sub_mul,Matrix.mul_sub];abel
  rw [he]
  exact originalShortWeightedAdd851 xi xk ρ _ _ _ _
    (originalShortWeightedMul851 xi xj xk ρ hρ (A-A0) B da b hDA hB hda hb)
    (originalShortWeightedMul851 xi xj xk ρ hρ A0 (B-B0) a db hA0 hDB ha hdb)
#print axioms originalShortRectProductDiff851
end
end XuGap.NativeSchwartz
