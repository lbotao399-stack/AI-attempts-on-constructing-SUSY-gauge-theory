import XuGap.ActualCommonRNDiagonalChargeAssembly
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H)

/-- Bounded literal band column register for one original spectral-
commuting generator. In the actual application each col is the RN
image of the original cut generator, not an independent generator. -/
structure ActualRNDiagonalRegister where
  col:ℕ→H→L[ℂ]H
  m:ℕ
  K:ℝ
  nonneg:0≤K
  bound:∀ j,‖col j‖≤K*(1+(j:ℝ))^m
  diagonal:∀ j k:ℕ,R.band k*col j=if j=k then col j else 0

variable {R}
def ActualRNDiagonalRegister.act (A:ActualRNDiagonalRegister R):Module.End ℂ R.smooth:=
  actualRNDiagonalCharge R A.col A.m A.K A.nonneg A.bound A.diagonal

theorem ActualRNDiagonalRegister.band (A:ActualRNDiagonalRegister R) (v:R.smooth) (k:ℕ):
    R.band k (A.act v)=A.col k (R.band k v):=
  actualRNDiagonalCharge_apply_band R A.col A.m A.K A.nonneg A.bound A.diagonal v k

/-- A linear equality on every literal physical energy band is exact on
this SAME rapid domain, using the original exhaustive spectral resolution. -/
theorem actualRNSmooth_ext_band (u v:R.smooth)
    (h:∀ k:ℕ,R.band k u=R.band k v):u=v:=by
  apply Subtype.ext
  exact tendsto_nhds_unique (R.exhaustive u) ((R.exhaustive v).congr' (Eventually.of_forall fun n=>by simp_rw [h]))

#print axioms XuGap.ActualRNDiagonalRegister.act
#print axioms XuGap.ActualRNDiagonalRegister.band
#print axioms XuGap.actualRNSmooth_ext_band
end XuGap
