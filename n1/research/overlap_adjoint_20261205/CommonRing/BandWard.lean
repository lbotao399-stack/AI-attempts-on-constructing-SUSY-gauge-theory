import CommonRing.OriginWard

/-! Only the original origin blocks between two unit energy bands enter. The two columns hitting the external vectors are bounded. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : UnitResolution H}
    (Q B : ActualRNDiagonalRegister R)
    (X Y : PointForm R.pieces) (b : Bool)

def BandWard : Prop :=
  ∀ j k (u v : H),
    ⟪R.band j u,Y.block 0 j k (R.band k v)⟫_ℂ =
    ⟪B.col j (R.band j u),X.block 0 j k (R.band k v)⟫_ℂ -
    actualRNFieldParityScalar b * ⟪R.band j u,X.block 0 j k (Q.col k (R.band k v))⟫_ℂ

theorem band_ward_origin (h : BandWard Q B X Y b) (u v : R.smooth) :
    Y.read 0 u v = X.read 0 (B.act u) v -
      actualRNFieldParityScalar b * X.read 0 u (Q.act v) := by
  apply tendsto_nhds_unique (Y.resolve 0 u v)
  apply ((X.resolve 0 (B.act u) v).sub
    ((X.resolve 0 u (Q.act v)).const_mul (actualRNFieldParityScalar b))).congr
  intro n
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change ⟪R.band j (B.act u),X.block 0 j k (R.band k v)⟫_ℂ -
    actualRNFieldParityScalar b * ⟪R.band j u,X.block 0 j k (R.band k (Q.act v))⟫_ℂ = _
  rw [B.band,Q.band]
  exact (h j k u v).symm

#print axioms XuGap.NativeSchwartz.BandWard
#print axioms XuGap.NativeSchwartz.band_ward_origin
end XuGap.NativeSchwartz
