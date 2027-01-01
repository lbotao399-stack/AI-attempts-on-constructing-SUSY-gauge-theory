import ActualFlagshipBareWilsonTopC3C4Initializer432
import ActualHardTwoPositiveRowsSymbol432
import Step05ActualStartupWilsonTopPhiLiftedLabels432

/-! Same RAW fine top gauge symbol, before hard-two Schur. The
generic ordinary-bare [] top initializer is valid on the
actual raw 2N gauge grid because its H=I ell is EXACTLY the
hard-fold input ell with actual σfine,cdfine and same contour.
It is NOT the hard-incoming MID history or an ordinary soft
step. The unused other row constants are tied to actual hard
parameters, not a new arbitrary fine fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix Filter
open scoped BigOperators Matrix Topology
variable {N:ℕ+}

def actualFirstRawTopRow432 (c:ActualHardRowConstants)(γ3:ℝ):ActualOrdinaryRowConstants:=
  ⟨c.σfine,c.σhard,c.cdfine,c.cdhard,γ3,c.fineRoot,c.hardRoot,c.lambdaRoot⟩

/-- Equality as actual analytic symbol, not just equality of
real p=0 or of scalar spectral bounds. -/
theorem actualFirstRawTopEllSymbolEq432 (c:ActualHardRowConstants)(γ3:ℝ)(p:HistMomentum):
    actualEllSymbol (actualOrdinaryBareDiagonalHistory432 [])
      (actualFirstRawTopRow432 c γ3).σfine
      (actualFirstRawTopRow432 c γ3).cdfine
      (actualFirstRawTopRow432 c γ3).fineRoot p=
        actualHardFineEllPhysical c p:=by
  unfold actualEllSymbol actualHardFineEllPhysical actualModifiedH
    actualModifiedHinv actualFirstRawTopRow432 actualOrdinaryBareDiagonalHistory432
  simp only [List.foldl_nil,actualOrdinaryBareRegularH432,Matrix.inv_one,Matrix.one_mul,Matrix.mul_one]

theorem actualFirstRawTopEllCoeffEq432 (c:ActualHardRowConstants)(γ3:ℝ)
    (z:LiftVector)(p q:HistTwo):
    actualFlagshipBareEllCoeff432 [] (actualFirstRawTopRow432 c γ3) z p q=
      actualPhysicalFourierCoefficient (restrictActualRealMomentum
        (actualHardFineEllPhysical c)) z p q:=by
  unfold actualFlagshipBareEllCoeff432
  congr 1
  funext k
  unfold restrictActualRealMomentum
  exact actualFirstRawTopEllSymbolEq432 c γ3 _

/-- Actual raw top period family is exactly twice the original
physical MID side, not a replacement growing-period fit. -/
def actualFirstRawTopPeriodFamily432
    (S:ActualFlagshipWilsonTopFamily432):ActualFlagshipWilsonTopFamily432 where
  period i:=S.period i*2
  grows:=tendsto_atTop_mono
    (fun i=>by change (S.period i).val≤(S.period i).val*2;omega) S.grows

/-- True RAW top canonical C3, then C4 with the newly generated
C3 transported quartic subtracted, using exact raw input row.
No initial zero C-bank assumption. Positive canonical terms
are later attached to their actual original masks. -/
def actualFirstRawTopC3Lifted432 (c:ActualHardRowConstants)(γ3:ℝ)
    (S:ActualFlagshipWilsonTopFamily432):ActualFlagshipC3LiftedBank432:=
  actualFlagshipTopC3Lifted432 (actualFirstRawTopRow432 c γ3)
    (actualFirstRawTopPeriodFamily432 S)

def actualFirstRawTopC4Lifted432 (c:ActualHardRowConstants)(γ3:ℝ)
    (S:ActualFlagshipWilsonTopFamily432):ActualFlagshipC4LiftedBank432:=
  actualFlagshipTopC4Lifted432 (actualFirstRawTopRow432 c γ3)
    (actualFirstRawTopPeriodFamily432 S) (actualFirstRawTopC3Lifted432 c γ3 S)

def actualFirstRawTopC3Prior432 (c:ActualHardRowConstants)(γ3:ℝ)
    (S:ActualFlagshipWilsonTopFamily432):
    ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record (N*2):=
  actualClassicalC3NextPrior432 (M:=N*2) (actualFirstRawTopC3Lifted432 c γ3 S)

def actualFirstRawTopC4Prior432 (c:ActualHardRowConstants)(γ3:ℝ)
    (S:ActualFlagshipWilsonTopFamily432):
    ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record (N*2):=
  actualClassicalC4NextPrior432 (M:=N*2) (actualFirstRawTopC4Lifted432 c γ3 S)

end Step17Source.Occupied.Marked
