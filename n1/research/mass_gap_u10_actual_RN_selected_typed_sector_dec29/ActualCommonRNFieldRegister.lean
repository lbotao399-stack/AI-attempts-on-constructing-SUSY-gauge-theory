import XuGap.ActualCommonRNFieldPointSample
import XuGap.ActualCommonRNFieldGraphBound
import XuGap.ActualCommonRNGradingAssembly
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H)

/-- Actual full-output band columns of one original compact test field,
with original weighted estimates retained as exact source data. -/
structure ActualRNFullFieldRegister where
  cols:ℕ→H→L[ℂ]H
  m:ℕ
  K:ℝ
  Knonneg:0≤K
  Kbound:∀ j,‖cols j‖≤K*(1+(j:ℝ))^m
  M:ℕ→ℕ
  L:ℕ→ℝ
  Lnonneg:∀ r,0≤L r
  Lbound:∀ r j k:ℕ,(1+(k:ℝ))^r*‖R.band k*cols j‖≤L r*(1+(j:ℝ))^(M r)

variable {R}
def ActualRNFullFieldRegister.act (F:ActualRNFullFieldRegister R):Module.End ℂ R.smooth:=
  actualRNFieldAct R F.cols F.m F.K F.Knonneg F.Kbound F.M F.L F.Lnonneg F.Lbound

theorem ActualRNFullFieldRegister.bound (F:ActualRNFullFieldRegister R) (r:ℕ) (v:R.smooth):
    R.pieces.p r (F.act v)≤2*F.L r*R.pieces.p (F.M r+2) v:=
  actualRNFieldAct_graphBound R F.cols F.m F.K F.Knonneg F.Kbound F.M F.L F.Lnonneg F.Lbound r v

def ActualRNFullFieldRegister.core (F G:ActualRNFullFieldRegister R)
    (hPair:∀ j k (v u:H),⟪F.cols j (R.band j v),R.band k u⟫_ℂ=⟪R.band j v,G.cols k (R.band k u)⟫_ℂ):CoreField R.smooth:=
  actualRNCoreField R F.cols G.cols F.m G.m F.K G.K F.Knonneg G.Knonneg F.Kbound G.Kbound F.M G.M F.L G.L F.Lnonneg G.Lnonneg F.Lbound G.Lbound hPair

#print axioms XuGap.ActualRNFullFieldRegister.act
#print axioms XuGap.ActualRNFullFieldRegister.bound
#print axioms XuGap.ActualRNFullFieldRegister.core
end XuGap
