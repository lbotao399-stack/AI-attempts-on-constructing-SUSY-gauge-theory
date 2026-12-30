import OriginalActualNativeGaugeLogJet851
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualFrameAnalyticObjective851
open ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators ContDiff
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra
variable {S A P : Type} [Fintype A] [Fintype P]

/-- The true native i-Pauli basis and original mean-zero coordinate
coefficients (as chosen on the physical frame patch). -/
def chartLie (B:S→A→Fin 3→ℝ) (x:S) (a:A) : Mat2 :=
  ∑ c, B x a c • colorBasis c

def chartVector (B:S→A→Fin 3→ℝ) (x:S) (z:A→ℝ) : Mat2 :=
  ∑ a,z a • chartLie B x a

abbrev Arg (A P:Type) := (A→ℝ) × (P→Mat2)

def realTraceCLM : Mat2 →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (n:=Fin 2) (α:=ℝ) (R:=ℂ)).toContinuousLinearMap

theorem realTraceCLM_apply (M:Mat2) : realTraceCLM M=traceReal M := rfl

/-- Exact actual frame objective in the original exponential chart.
Each W is the true preliminary-pair-preliminary ordered matrix,
so independent W coordinates are only a calculus parameterization,
to be pulled back by those same physical paths. True inverse
exp(-xi) and original normalized pair weight retained. -/
def frameObjective (B:S→A→Fin 3→ℝ) (left right:P→S) (w:P→ℝ)
    (zW:Arg A P) : ℝ :=
  ∑ p,w p*(1-realTraceCLM
    (NormedSpace.exp ℝ (chartVector B (left p) zW.1) *
    zW.2 p * NormedSpace.exp ℝ (-chartVector B (right p) zW.1))/2)

theorem chartVector_smooth (B:S→A→Fin 3→ℝ) (x:S) :
    ContDiff ℝ ∞ (chartVector B x) := by
  unfold chartVector
  apply ContDiff.sum
  intro a _
  exact (ContinuousLinearMap.proj a : (A→ℝ)→L[ℝ]ℝ).contDiff.smul contDiff_const

theorem expSmooth : ContDiff ℝ ∞ (NormedSpace.exp ℝ : Mat2→Mat2) :=
  contDiff_iff_contDiffAt.mpr fun x=>(NormedSpace.exp_analytic x).contDiffAt

/-- Actual original finite objective is smooth in all physical chart
directions and actual ordered-pair coefficients, without assuming
smoothness of a subsequently fitted predictor. -/
theorem frameObjective_smooth (B:S→A→Fin 3→ℝ) (left right:P→S) (w:P→ℝ) :
    ContDiff ℝ ∞ (frameObjective B left right w) := by
  unfold frameObjective
  apply ContDiff.sum
  intro p _
  apply contDiff_const.mul
  apply contDiff_const.sub
  apply ContDiff.div_const
  apply realTraceCLM.contDiff.comp
  apply ContDiff.mul
  · apply ContDiff.mul
    · exact expSmooth.comp ((chartVector_smooth B (left p)).comp contDiff_fst)
    · exact (ContinuousLinearMap.proj p : (P→Mat2)→L[ℝ]Mat2).contDiff.comp contDiff_snd
  · exact expSmooth.comp (((chartVector_smooth B (right p)).comp contDiff_fst).neg)

variable [DecidableEq A]

/-- True chart force: the derivative of the actual objective in
one physical mean-zero coordinate, holding every W fixed. -/
def frameForce (B:S→A→Fin 3→ℝ) (left right:P→S) (w:P→ℝ)
    (zW:Arg A P) : A→ℝ :=
  fun a=>fderiv ℝ (frameObjective B left right w) zW (Pi.single a 1,0)

theorem frameForce_smooth (B:S→A→Fin 3→ℝ) (left right:P→S) (w:P→ℝ) :
    ContDiff ℝ ∞ (frameForce B left right w) := by
  apply contDiff_pi.mpr
  intro a
  exact ((frameObjective_smooth B left right w).contDiff_fderiv_apply (m:=∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

end
end XuGap.ActualFrameAnalyticObjective851
#print axioms XuGap.ActualFrameAnalyticObjective851.chartVector_smooth
#print axioms XuGap.ActualFrameAnalyticObjective851.expSmooth
#print axioms XuGap.ActualFrameAnalyticObjective851.frameObjective_smooth
#print axioms XuGap.ActualFrameAnalyticObjective851.frameForce_smooth
