import ActualHistoryHardBaseGmerBound432
import ActualHistoryPoleAnalytic432
import ActualHistoryCumulativeNoiseSuffix432
import Mathlib.Analysis.Real.Pi.Bounds

/-! One numerical complex physical cube for every admitted
actual finite hard2+odd history. Screen every actual recursive
nonprincipal denominator by the literal total digit alias,
without ever requiring principal s≠0. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

def ActualHistoryNumericalCube432 (p:HistMomentum):Prop:=
  ∀i,|(p i).re|≤Real.pi+1/100 ∧ |(p i).im|≤1/100

theorem actualHistoryNumericalCubeWide432 (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ∀i,|(p i).re|≤3*Real.pi/2:=by
  intro i
  linarith [(hp i).1,Real.pi_gt_three]

theorem actualHistAliasNumericalCube432 (P:ℕ)(hP:P%2=1)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)(l:HistAlias P):
    ActualHistoryNumericalCube432 (histAliasMomentum P p l):=by
  have hPn:0<P:=by omega
  have hPr:0<(P:ℝ):=by exact_mod_cast hPn
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  intro i
  constructor
  · rw [actualHistAliasRe432,abs_div,abs_of_pos hPr]
    apply (div_le_iff₀ hPr).mpr
    calc
      _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 P l i|:=abs_add_le _ _
      _≤Real.pi+1/100+2*Real.pi*((P-1:ℝ)/2):=by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
        exact add_le_add (hp i).1 (mul_le_mul_of_nonneg_left
          (actualHistAliasOffsetBound432 P hP l i) (by positivity))
      _≤_:=by nlinarith
  · rw [actualHistAliasImag432 P hPn p l i,abs_div,abs_of_pos hPr]
    apply (div_le_iff₀ hPr).mpr
    linarith [(hp i).2]

theorem actualHistScaleNumericalCube432 (P:ℕ)(hP:P%2=1)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p):
    ActualHistoryNumericalCube432 (histScale P p):=by
  have hPn:0<P:=by omega
  rw [←histAliasPrincipalMomentum P hPn p]
  exact actualHistAliasNumericalCube432 P hP p hp _

theorem actualHistCumulativeWidthOdd432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,s.L%2=1):
    (actualHistCumulative432 steps).width%2=1:=by
  induction steps using List.reverseRecOn with
  | nil=>decide
  | append_singleton ss s ih=>
    rw [actualHistCumulativeAppendLast432]
    exact actualHistAppendCumulativeOdd432 (actualHistCumulative432 ss) s
      (ih (fun t ht=>hL t (by simp [ht]))) (hL s (by simp))

/-- Previous actual history evaluated on a nonprincipal next
ordinary alias is safe on the whole complex numerical cube. -/
theorem actualHistCumulativeNextNonprincipalSafe432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (s:ActualOrdinaryHistoryStep)(hs:s.L%2=1)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)
    (l:HistAlias s.L)(hl:l≠histPrincipalAlias s.L s.hL):
    (actualDiagonalHistory steps).s (histAliasMomentum s.L p l)≠0:=by
  let C:=actualHistCumulative432 steps
  let A:=C.width
  have hA:A%2=1:=actualHistCumulativeWidthOdd432 steps hL
  have hAp:0<A:=by omega
  have hC:=actualDiagonalHistoryCumulativePrincipal432 steps
  let a:=histPrincipalAlias A hAp
  let d:=actualHistAliasDigitEquiv432 A s.L (a,l)
  have hAP:(A*s.L)%2=1:=by simp [Nat.mul_mod,hA,hs]
  have hd:d≠histPrincipalAlias (A*s.L) (by omega) :=by
    intro h
    exact hl ((actualHistAliasDigitPrincipal432 A s.L hA hs a l).mp h).2
  have hK:histScale A (histAliasMomentum s.L p l)=histAliasMomentum (A*s.L) p d:=by
    rw [←histAliasPrincipalMomentum A hAp]
    exact actualHistAliasNestedMomentum432 A s.L hA hs p a l
  have hn:=actualHistHardNonprincipalDenominator432 (A*s.L) hAP p d hd
    (actualHistoryNumericalCubeWide432 p hp) (fun i=>(hp i).2)
  have hD:0≤actualHistAliasSquare432 (A*s.L) d:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hW:0<A*s.L:=Nat.mul_pos hAp s.hL
  have hr:0<((A*s.L:ℕ):ℝ):=by exact_mod_cast hW
  have hPos:0<‖actualHardTwoPoleSplit.s (histAliasMomentum (A*s.L) p d)‖:=
    (show 0<(1+actualHistAliasSquare432 (A*s.L) d)/(72*((A*s.L:ℕ):ℝ)^2) by positivity).trans_le hn
  rw [hC.s]
  change (A:ℂ)^2*actualHardTwoPoleSplit.s (histScale A (histAliasMomentum s.L p l))≠0
  rw [hK]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hAp.ne')) (norm_pos_iff.mp hPos)

/-- Actual literal recursively stored pole split holomorphic
on one fixed numerical cube for *every* admitted history. -/
theorem actualDiagonalHistoryUniformPoleAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ActualHistoryPoleAnalyticAt432 (actualDiagonalHistory steps) p:=by
  induction steps using List.reverseRecOn generalizing p with
  | nil=>
    apply actualHardTwoPoleAnalyticAt432
    intro l hl
    have h:=actualHardTwoNonprincipalDelta432 p l (Finset.mem_erase.mp hl).1
      (actualHistoryNumericalCubeWide432 p hp) (fun i=>(hp i).2)
    exact norm_pos_iff.mp ((by norm_num : 0<(1/8:ℝ)).trans_le h)
  | append_singleton ss s ih=>
    have hs:=hL s (by simp)
    have hss:∀t∈ss,t.L%2=1:=fun t ht=>hL t (by simp [ht])
    unfold actualDiagonalHistory
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    apply actualOrdinaryPoleStepAnalyticAt432
    · exact ih hss _ (actualHistScaleNumericalCube432 s.L hs p hp)
    · intro l _
      exact ih hss _ (actualHistAliasNumericalCube432 s.L hs p hp l)
    · intro l hl
      exact actualHistCumulativeNextNonprincipalSafe432 ss hss s hs p hp l
        (Finset.mem_erase.mp hl).1

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformPoleAnalytic432
