import ActualHistoricalIncomingBadReentryJan02
import ActualPhysicalRowMatrixRegistration432

/-! Original N=1 chronological reference x_s, not the fitted
stationary center c_s or the actual trial beta. Components
24 Dec §1 (blob 78e89b5f5123d3c7a9104642d7f2c4751a5217e4)
uses y=x+(11/(3pi²))*log L, t=tau(y), output t'=tau(x).
Stationary schedule 26 Dec §1 (blob
2aed01970a66f66d323d33ed362d1e66aabe5280) fixes
x_s=x+(11/(3pi²))*log M_(0,s), step s+1 -> s.
Trajectory 24 Dec §1 fixes thresholds from reference x separately
from each actual real/complex trial. No fresh fit or mass gap.
Native source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualPhysicalRowPriceBinding851
noncomputable section

/-- Product M_(0,s) of the literal fixed original ratios in
finer-depth order. L_(s+1) is the ratio at incoming index J_(s+1)
of the reverse physical step s+1 -> s; L_0 is unused. -/
def actualHistoricalReferenceProductJan02(L:ℕ→ℕ):ℕ→ℝ
  | 0=>1
  | s+1=>actualHistoricalReferenceProductJan02 L s*(L (s+1):ℝ)

theorem actualHistoricalReferenceProductPosJan02(L:ℕ→ℕ)(hL:∀s,0<L (s+1))
    (s:ℕ):0<actualHistoricalReferenceProductJan02 L s:=by
  induction s with
  | zero=>simp [actualHistoricalReferenceProductJan02]
  | succ s ih=>
    exact mul_pos ih (by exact_mod_cast hL s)

def actualHistoricalReferenceXJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℝ:=
  x+(11/(3*Real.pi^2))*Real.log (actualHistoricalReferenceProductJan02 L s)

theorem actualHistoricalReferenceXZeroJan02(x:ℝ)(L:ℕ→ℕ):
    actualHistoricalReferenceXJan02 x L 0=x:=by
  simp [actualHistoricalReferenceXJan02,actualHistoricalReferenceProductJan02]

/-- Exact original increment, not an approximate neighboring
ratio or a trial-center difference. -/
theorem actualHistoricalReferenceXSuccJan02(x:ℝ)(L:ℕ→ℕ)(hL:∀s,0<L (s+1))(s:ℕ):
    actualHistoricalReferenceXJan02 x L (s+1)=actualHistoricalReferenceXJan02 x L s+
      (11/(3*Real.pi^2))*Real.log (L (s+1):ℝ):=by
  have hM:=actualHistoricalReferenceProductPosJan02 L hL s
  have hLs:0<(L (s+1):ℝ):=by exact_mod_cast hL s
  unfold actualHistoricalReferenceXJan02
  rw [actualHistoricalReferenceProductJan02,Real.log_mul hM.ne' hLs.ne']
  ring

def actualHistoricalReferenceTauJan02(y:ℝ):ℝ:=
  (Real.sqrt y)⁻¹*Real.exp ((Real.log (Real.log y))^2)

/-- One reference threshold per physical lattice level, frozen
before actual fit, selector, auxiliary law and Gaussian use. -/
def actualHistoricalLevelThresholdJan02(x:ℝ)(L:ℕ→ℕ)(s:ℕ):ℝ:=
  actualHistoricalReferenceTauJan02 (actualHistoricalReferenceXJan02 x L s)

/-- Construct ordinary scalar schedule before the physical
source is chosen. The already independently fixed bf/bc/rsel
parameters are preserved, only t and tc are the genuine
chronological threshold pair instead of unrelated reals. -/
def actualHistoricalOrdinaryScalarsJan02
    (x:ℝ)(L:ℕ→ℕ)(base:ℕ→ActualPhysicalRowScalars)(s:ℕ):ActualPhysicalRowScalars:=
  {base s with
    t:=actualHistoricalLevelThresholdJan02 x L (s+1)
    tc:=actualHistoricalLevelThresholdJan02 x L s}

theorem actualHistoricalOrdinaryScalarAdjacentJan02
    (x:ℝ)(L:ℕ→ℕ)(base:ℕ→ActualPhysicalRowScalars)(s:ℕ):
    (actualHistoricalOrdinaryScalarsJan02 x L base (s+1)).tc=
      (actualHistoricalOrdinaryScalarsJan02 x L base s).t:=rfl

theorem actualHistoricalOrdinaryScalarsRetainJan02
    (x:ℝ)(L:ℕ→ℕ)(base:ℕ→ActualPhysicalRowScalars)(s:ℕ):
    (actualHistoricalOrdinaryScalarsJan02 x L base s).bf=(base s).bf∧
    (actualHistoricalOrdinaryScalarsJan02 x L base s).bc=(base s).bc∧
    (actualHistoricalOrdinaryScalarsJan02 x L base s).rsel=(base s).rsel:=⟨rfl,rfl,rfl⟩

/-- First compound may have its separate actual finite input
reference y chosen by the original startup. Its outgoing
reference is still the same actual chosen physical level s.
No assumption that the hard2+soft increment is ordinary. -/
def actualHistoricalFirstScalarsJan02(x:ℝ)(L:ℕ→ℕ)
    (base:ActualPhysicalRowScalars)(y:ℝ)(s:ℕ):ActualPhysicalRowScalars:=
  {base with
    t:=actualHistoricalReferenceTauJan02 y
    tc:=actualHistoricalLevelThresholdJan02 x L s}

theorem actualHistoricalFirstOrdinaryAdjacentJan02
    (x:ℝ)(L:ℕ→ℕ)(baseFirst:ActualPhysicalRowScalars)
    (base:ℕ→ActualPhysicalRowScalars)(y:ℝ)(s:ℕ):
    (actualHistoricalFirstScalarsJan02 x L baseFirst y (s+1)).tc=
      (actualHistoricalOrdinaryScalarsJan02 x L base s).t:=rfl

section Registered
variable {n m:ℕ}[NeZero n][NeZero m]
variable (x:ℝ)(L:ℕ→ℕ)(base:ℕ→ActualPhysicalRowScalars)(s:ℕ)
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(U Ubar:Config n)
variable (W:Config m)(Q:RegisteredBond m→SU2)(cut:ℕ)

/-- The historical output is the actual W argument of the
registered preceding physical step. The SAME raw native W
is the next input of the current numerical prior coefficient.
Exact registry fields and threshold equality are definitional. -/
theorem actualHistoricalOrdinaryRegisteredFlagReentryJan02(p:Site m):
    actualOldIncomingFlagBad432 W
      (actualHistoricalOrdinaryScalarsJan02 x L base s).t p=true↔
    toNativeSite p∈actualOutputBadSites
      (registeredOrdinaryInput S step c
        (actualHistoricalOrdinaryScalarsJan02 x L base (s+1)) U Ubar W Q cut):=by
  exact actualHistoricalRegisteredBadReentryJan02 _ _ _ rfl rfl
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) p

end Registered
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalReferenceXSuccJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalOrdinaryScalarAdjacentJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalOrdinaryRegisteredFlagReentryJan02
