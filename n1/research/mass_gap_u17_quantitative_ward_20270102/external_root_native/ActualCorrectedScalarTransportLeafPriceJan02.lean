import ActualCorrectedCompactWickFactoryJan02
import ActualOldHistoryContourCorrectorCompletePrice432
import ActualOldHistoryFreeEndWeightedPathPrice432
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Fixed actual Fourier scalar modulus for the original direct
free ends and compression corrector. No numerical sampled field,
and no independent price callback. The tracked original variable
box gives the column scalar, with its literal transport bank
imported as original source. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read:Type}

/-- Literal physical 3x3 adjoint transport has operator norm 1,
not merely entry bound 1. Use the actual L2Operator norm. -/
theorem actualPaperAdjointOpNormJan02 (g:Paper.SU2):
    ‖Paper.adjoint g‖=1:=by
  have hh:(Paper.adjoint g)*(Paper.adjoint g)ᴴ=1:=
    Unitary.mul_star_self_of_mem (Paper.adjoint_unitary g)
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self ((Paper.adjoint g)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose,hh,norm_one,Matrix.l2_opNorm_conjTranspose] at h
  nlinarith [norm_nonneg (Paper.adjoint g)]

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)

def actualCorrectorCompactScalarJan02(ζ:ℂ)(i j:SpinCompression N M)(d:LiftVector):ℝ:=
  if actualOldCompressionEndpointOK432 s.L s.positive i j d then
    ‖actualFreeEndFourier (actualOldHistoryCellResolvent432 hs s ζ) d
      (actualSpinCompressionCellIndex s.L s.positive i)
      (actualSpinCompressionCellIndex s.L s.positive j)‖
  else 0

def actualCorrectorCompactPriceJan02(ζ:ℂ):
    ActualColorLabelMajorantJan02
      (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ U cut r a) where
  price:=actualCorrectorCompactScalarJan02 hs s ζ
  nonneg i j d:=by unfold actualCorrectorCompactScalarJan02;split <;> positivity
  bound i j d:=by
    unfold actualCorrectorCompactScalarJan02 actualOldCompressionEndpointOK432
    by_cases h:actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i j d))=actualSpinCompressionFineSite s.L j
    · simp [actualOldHistoryCellCorrectorBank432,h,norm_smul,norm_mul,
        actualOldHistoryPaperAPNorm432,actualPaperAdjointOpNormJan02]
    · simp [actualOldHistoryCellCorrectorBank432,h]

def actualFreeParticleCompactScalarJan02(i:SpinSite M)(j:SpinSite N)(d:LiftVector):ℝ:=
  if actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d then
    ‖actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d i.2
      (actualFineCellIndex s.L s.positive j)‖
  else 0

def actualFreeParticleCompactPriceJan02:
    ActualColorLabelMajorantJan02
      (actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a) where
  price:=actualFreeParticleCompactScalarJan02 hs s
  nonneg i j d:=by unfold actualFreeParticleCompactScalarJan02;split <;> positivity
  bound i j d:=by
    unfold actualFreeParticleCompactScalarJan02 actualOldParticleEndpointOK432
    by_cases h:actualOccupiedPaperRouteEnd (actualSmoothRoot s.L i.1)
      (canonicalRoute (actualFreeEndLift s.L s.positive j d true))=j.1
    · simp [actualOldHistoryFreeParticleEndBank432,h,norm_smul,norm_mul,
        actualOldHistoryPaperAPNorm432,actualPaperAdjointOpNormJan02]
    · simp [actualOldHistoryFreeParticleEndBank432,h]

def actualFreeHoleCompactScalarJan02(i:SpinSite N)(j:SpinSite M)(d:LiftVector):ℝ:=
  if actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d then
    ‖actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d
      (actualFineCellIndex s.L s.positive i) j.2‖
  else 0

def actualFreeHoleCompactPriceJan02:
    ActualColorLabelMajorantJan02
      (actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a) where
  price:=actualFreeHoleCompactScalarJan02 hs s
  nonneg i j d:=by unfold actualFreeHoleCompactScalarJan02;split <;> positivity
  bound i j d:=by
    unfold actualFreeHoleCompactScalarJan02 actualOldHoleEndpointOK432
    by_cases h:actualOccupiedPaperRouteEnd i.1
      (canonicalRoute (actualFreeEndLift s.L s.positive i d false))=actualSmoothRoot s.L j.1
    · simp [actualOldHistoryFreeHoleEndBank432,h,norm_smul,norm_mul,
        actualOldHistoryPaperAPNorm432,actualPaperAdjointOpNormJan02]
    · simp [actualOldHistoryFreeHoleEndBank432,h]

/-- Actual variable smooth column is one scalar times a unitary
whole transporter on a live label. This compact-only constant
allows even the zero geometry branch; the sharp row cap must
retain the original actual endpoint acceptance. -/
def actualSmoothColumnCompactPriceJan02 :
    ActualColorLabelMajorantJan02
      (actualOldHistoryCurrentS432 (M:=M) s U cut a r) where
  price _ _ _:=‖actualFirstVariableColumnScalar s.L s.m‖
  nonneg _ _ _:=norm_nonneg _
  bound i j p:=by
    unfold actualOldHistoryCurrentS432 actualFirstVariableSmoothColorColumnBank
    split <;> simp [norm_smul,norm_mul,actualOldHistoryPaperAPNorm432,
      actualPaperAdjointOpNormJan02]

end
end Step17Source.Occupied.Marked
