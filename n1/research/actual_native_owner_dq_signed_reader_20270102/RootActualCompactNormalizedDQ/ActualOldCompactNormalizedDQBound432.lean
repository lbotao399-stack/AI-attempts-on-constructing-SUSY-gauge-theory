import Step05ActualOriginalNormalizedMeanGeneric432
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A compact nonzero domain of the original normalized connector mean has a
finite derivative and color-response bound. Direction is retained as an actual
tangent vector. Neither differentiability nor continuity of a minimizing selector
is assumed. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A]
def actualOldNormalizedMeanDirectionalMatrix432(Q:A→Mat2)(x v:A):Mat2:=
  fun i j=>fderiv ℝ (fun y=>actualFirstProtectedNormalizedMean432 (Q y) i j) x v

def actualOldNormalizedMeanDirectionalColor432(Q:A→Mat2)(x v:A)(c:Fin 3):ℝ:=
  colorCoeff (actualOldNormalizedMeanDirectionalMatrix432 Q x v*
    star (actualFirstProtectedNormalizedMean432 (Q x))) c

theorem actualOldNormalizedMeanDirColorContinuousAt432(Q:A→Mat2)
    (hQ:∀ i j,ContDiff ℝ ⊤ (fun x=>Q x i j))(x v:A)(c:Fin 3)(hn:Q x≠0):
    ContinuousAt (fun xv:A×A=>actualOldNormalizedMeanDirectionalColor432 Q xv.1 xv.2 c) (x,v):=by
  have hs:∀i j,ContDiffAt ℝ ⊤ (fun y=>actualFirstProtectedNormalizedMean432 (Q y) i j) x:=
    fun i j=>rawTopActualNormalizedMeanAtEntrySmooth432 x Q (fun i j=>(hQ i j).contDiffAt) hn i j
  have hD:∀i j,ContinuousAt (fun xv:A×A=>actualOldNormalizedMeanDirectionalMatrix432 Q xv.1 xv.2 i j) (x,v):=by
    intro i j
    exact ((hs i j).continuousAt_fderiv (by simp)).comp continuous_fst.continuousAt |>.clm_apply continuous_snd.continuousAt
  have hN:∀i j,ContinuousAt (fun xv:A×A=>actualFirstProtectedNormalizedMean432 (Q xv.1) i j) (x,v):=
    by
    intro i j
    change ContinuousAt ((fun y:A=>actualFirstProtectedNormalizedMean432 (Q y) i j) ∘ Prod.fst) (x,v)
    exact (hs i j).continuousAt.comp (continuous_fst.continuousAt : ContinuousAt (Prod.fst : A×A→A) (x,v))
  let B:A×A→Mat2:=fun xv=>actualOldNormalizedMeanDirectionalMatrix432 Q xv.1 xv.2 *
    star (actualFirstProtectedNormalizedMean432 (Q xv.1))
  have hB:∀i j,ContinuousAt (fun xv=>B xv i j) (x,v):=by
    intro i j
    simp only [B,Matrix.mul_apply,Matrix.star_apply]
    simp only [Fin.sum_univ_two]
    exact ((hD i 0).mul (continuous_star.continuousAt.comp (hN j 0))).add
      ((hD i 1).mul (continuous_star.continuousAt.comp (hN j 1)))
  have h0:=fun xv=> (colorCoeff_formula (B xv)).1
  have h1:=fun xv=> (colorCoeff_formula (B xv)).2.1
  have h2:=fun xv=> (colorCoeff_formula (B xv)).2.2
  change ContinuousAt (fun xv=>colorCoeff (B xv) c) (x,v)
  have hc:c=0∨c=1∨c=2:=by omega
  rcases hc with hc|hc|hc
  · rw [hc]
    simp_rw [h0]
    exact ((Complex.continuous_im.continuousAt.comp (hB 0 1)).add
      (Complex.continuous_im.continuousAt.comp (hB 1 0))).div_const 2
  · rw [hc]
    simp_rw [h1]
    exact ((Complex.continuous_re.continuousAt.comp (hB 0 1)).sub
      (Complex.continuous_re.continuousAt.comp (hB 1 0))).div_const 2
  · rw [hc]
    simp_rw [h2]
    exact ((Complex.continuous_im.continuousAt.comp (hB 0 0)).sub
      (Complex.continuous_im.continuousAt.comp (hB 1 1))).div_const 2

theorem actualOldNormalizedMeanDirColorCompactBound432(Q:A→Mat2)
    (hQ:∀ i j,ContDiff ℝ ⊤ (fun x=>Q x i j))(K:Set A)(V:Set A)
    (hK:IsCompact K)(hV:IsCompact V)(hn:∀x∈K,Q x≠0)(c:Fin 3):
    ∃B:ℝ,∀x∈K,∀v∈V,|actualOldNormalizedMeanDirectionalColor432 Q x v c|≤B:=by
  let f:A×A→ℝ:=fun xv=>|actualOldNormalizedMeanDirectionalColor432 Q xv.1 xv.2 c|
  have hc:ContinuousOn f (K×ˢV):=by
    intro xv hx
    exact (actualOldNormalizedMeanDirColorContinuousAt432 Q hQ xv.1 xv.2 c (hn _ hx.1)).abs.continuousWithinAt
  obtain ⟨B,hB⟩:BddAbove (f '' (K×ˢV)):=(hK.prod hV).bddAbove_image hc
  exact ⟨B,fun x hx v hv=>hB ⟨(x,v),⟨hx,hv⟩,rfl⟩⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNormalizedMeanDirColorContinuousAt432
#print axioms Step17Source.Occupied.HardTwo.actualOldNormalizedMeanDirColorCompactBound432
