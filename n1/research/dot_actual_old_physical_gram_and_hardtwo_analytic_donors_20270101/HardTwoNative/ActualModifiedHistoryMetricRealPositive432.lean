import ActualDiagonalHistoryRealMetric432
import ActualModifiedHistoryMetricAnalytic432
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! Literal real positivity of original modified ordinary H.
The analytic reverse momentum transpose is Hermitian adjoint
ONLY on real p. Actual positive cumulative diagonal metric,
nonnegative σ, and true complementary d2 term. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

theorem actualDiagonalHistoryHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualRegularHsymbol (actualDiagonalHistory steps) p).PosDef:=by
  unfold actualRegularHsymbol
  apply Matrix.PosDef.diagonal
  intro I
  obtain ⟨r,hr,he⟩:=actualDiagonalHistoryHentryPositive432 steps hL hκ p hp I
  rw [he]
  exact_mod_cast hr

theorem actualHistDnextRealStar432 (r:ℕ)(p:HistMomentum)(hp:∀i,(p i).im=0):
    histDnextStar r p=(histDnext r p)ᴴ:=by
  ext I J
  unfold histDnextStar
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,histDnext,star_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:J.val.erase a=I.val
  · simp [ha]
    exact actualHistQStarReal432 p hp a
  · simp [ha]

theorem actualModifiedHistoryHinvPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedHinv (actualDiagonalHistory steps) σ p).PosDef:=by
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualDiagonalHistory steps) p)⁻¹
  let D:=histDnext 2 p
  have hHi:Hi.PosDef:=(actualDiagonalHistoryHPosDefReal432 steps hL hκ p hp).inv
  have hD:(D*Hi)ᴴ*(D*Hi)=(Hi*histDnextStar 2 p*D*Hi):=by
    rw [Matrix.conjTranspose_mul,hHi.1,
      ←actualHistDnextRealStar432 2 p (fun i=>(hp i).1)]
    simp [Matrix.mul_assoc,D]
  have hPSD:(Hi*histDnextStar 2 p*D*Hi).PosSemidef:=by
    rw [←hD]
    exact Matrix.posSemidef_conjTranspose_mul_self (D*Hi)
  exact hHi.add_posSemidef (hPSD.smul (by exact_mod_cast hσ : (0:ℂ)≤(σ:ℂ)))

theorem actualModifiedHistoryHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedH (actualDiagonalHistory steps) σ p).PosDef:=
  (actualModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).inv

theorem actualModifiedHistoryHAnalyticAtReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p:=
  actualModifiedHistoryHAnalyticAt432 _ σ p
    (actualDiagonalHistoryRegularHAnalyticAtRealCube432 steps hL hκ p hp)
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (actualDiagonalHistoryHPosDefReal432 steps hL hκ p hp).isUnit))
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (actualModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).isUnit))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualModifiedHistoryHPosDefReal432
#print axioms Step17Source.Occupied.HardTwo.actualModifiedHistoryHAnalyticAtReal432
