import ActualRegularHistorySeamMetric432
import Mathlib.Data.Complex.BigOperators

/-! True punctured REAL momentum domain of actual diagonal covariance.
The physical puncture is some nonzero q, not arbitrary nonzero complex
momentum; complex s has a larger zero locus. On this domain the
entire admitted hard-two/ordinary variable history has nonzero
principal s and actual full covariance agrees at every unit seam.
No assuming periodicity of s,a,b,R or arbitrary covariance. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def ActualHistoryRealPuncture432 (p:HistMomentum):Prop:=
  (∀i,(p i).im=0) ∧ ∃i,histQ p i≠0

theorem actualHistQStarReal432 (p:HistMomentum)
    (hp:∀i,(p i).im=0)(i:Fin 4):
    histQstar p i=star (histQ p i):=by
  have hc:star (p i)=p i:=by
    apply Complex.ext <;> simp [hp i]
  change Complex.exp (Complex.I * (-p i)) - 1 =
    (starRingEnd ℂ) (Complex.exp (Complex.I * p i)-1)
  have hc' : (starRingEnd ℂ) (p i)=p i := hc
  rw [map_sub,map_one,←Complex.exp_conj,map_mul,Complex.conj_I,hc']
  congr 1
  ring

theorem actualHistoryDeltaNonzero432 (p:HistMomentum)
    (hp:ActualHistoryRealPuncture432 p):histDelta p≠0:=by
  have h:(histDelta p).re=∑i:Fin 4,Complex.normSq (histQ p i):=by
    unfold histDelta
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actualHistQStarReal432 p hp.1 i]
    change (histQ p i * (starRingEnd ℂ) (histQ p i)).re = _
    rw [Complex.mul_conj]
    simp
  obtain ⟨j,hj⟩:=hp.2
  have hpos:0<Complex.normSq (histQ p j):=Complex.normSq_pos.mpr hj
  have hle:Complex.normSq (histQ p j)≤∑i:Fin 4,Complex.normSq (histQ p i):=
    Finset.single_le_sum (fun i _=>Complex.normSq_nonneg (histQ p i)) (Finset.mem_univ j)
  intro hz
  rw [hz,Complex.zero_re] at h
  linarith

theorem actualHistoryTranslatePuncture432 (p:HistMomentum)
    (d:ActualHistoryIntShift432)(hp:ActualHistoryRealPuncture432 p):
    ActualHistoryRealPuncture432 (actualHistoryMomentumTranslate432 p d):=by
  constructor
  · intro i
    simp [actualHistoryMomentumTranslate432,Complex.mul_im,hp.1 i]
  · obtain ⟨j,hj⟩:=hp.2
    exact ⟨j,by rw [actualHistQPeriod432]; exact hj⟩

theorem actualHistoryScalePuncture432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:ActualHistoryRealPuncture432 p):
    ActualHistoryRealPuncture432 (histScale L p):=by
  constructor
  · intro i
    simp [histScale,Complex.div_im,hp.1 i]
  · obtain ⟨j,hj⟩:=hp.2
    refine ⟨j,?_⟩
    intro hz
    apply hj
    rw [←actualHistLineQChain432 L hL p j,hz,zero_mul]

/-- A fine alias of a physical punctured real momentum is again
punctured real. Its exact integer shift precedes scale division. -/
theorem actualHistoryAliasPhysicalPuncture432
    (L:ℕ)(hL:0<L)(p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)
    (l:HistAlias L):ActualHistoryRealPuncture432 (histAliasMomentum L p l):=by
  let d:ActualHistoryIntShift432:=fun i=>(l i).val-(((L-1)/2:ℕ):ℤ)
  have h:histAliasMomentum L p l=histScale L (actualHistoryMomentumTranslate432 p d):=by
    funext i
    unfold histAliasMomentum histScale actualHistoryMomentumTranslate432
    simp [d]
    have hc : (((L-1)/2:ℕ):ℂ) = (((((L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (L-1) 2)
    rw [hc]
  rw [h]
  exact actualHistoryScalePuncture432 L hL _ (actualHistoryTranslatePuncture432 p d hp)

def ActualHistoryRealPoleSafe432 (S:ActualDiagonalPoleSplit):Prop:=
  ∀p,ActualHistoryRealPuncture432 p→S.s p≠0

def ActualHistoryRealUnitSeam432 (S:ActualDiagonalPoleSplit):Prop:=
  ∀p,ActualHistoryRealPuncture432 p→∀axis i:Fin 4,
    S.Gmer (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=S.Gmer p i

theorem actualHardHistoryRealPoleSafe432:
    ActualHistoryRealPoleSafe432 actualHardTwoPoleSplit:=by
  intro p hp
  change (4:ℂ)*histDelta (histScale 2 p)≠0
  exact mul_ne_zero (by norm_num)
    (actualHistoryDeltaNonzero432 _ (actualHistoryScalePuncture432 2 (by decide) p hp))

theorem actualHardHistoryRealUnitSeam432:
    ActualHistoryRealUnitSeam432 actualHardTwoPoleSplit:=by
  intro p hp axis i
  exact actualHardTwoCovarianceSeam432 p axis i
    (actualHistoryDeltaNonzero432 _
      (actualHistoryScalePuncture432 2 (by decide) p hp))
    (actualHistoryDeltaNonzero432 _
      (actualHistoryScalePuncture432 2 (by decide) _
        (actualHistoryTranslatePuncture432 p (Pi.single axis 1) hp)))

theorem actualOrdinaryHistoryRealPoleSafe432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hS:ActualHistoryRealPoleSafe432 S):
    ActualHistoryRealPoleSafe432 (actualOrdinaryPoleStep S step):=by
  intro p hp
  change (step.L:ℂ)^2*S.s (histScale step.L p)≠0
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast step.hL.ne'))
    (hS _ (actualHistoryScalePuncture432 step.L step.hL p hp))

/-- At a unit coarse seam the actual residue permutation wraps
only one coordinate by one period; no all-shifts premise needed
for the induction. The fine mode is a true alias of the same p. -/
theorem actualOrdinaryHistoryRealUnitSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)
    (hS:ActualHistoryRealPoleSafe432 S)(hSeam:ActualHistoryRealUnitSeam432 S):
    ActualHistoryRealUnitSeam432 (actualOrdinaryPoleStep S step):=by
  intro p hp axis i
  apply actualOrdinaryPoleCovarianceSeam432 S step hL p axis i
  · exact hS _ (actualHistoryScalePuncture432 step.L step.hL p hp)
  · exact hS _ (actualHistoryScalePuncture432 step.L step.hL _
      (actualHistoryTranslatePuncture432 p (Pi.single axis 1) hp))
  · intro l
    dsimp
    let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
    have hk:ActualHistoryRealPuncture432 k:=
      actualHistoryAliasPhysicalPuncture432 step.L step.hL p hp _
    change S.Gmer (actualHistoryMomentumTranslate432 k
      (actualHistoryAliasWrap432 step.L axis l)) i=S.Gmer k i
    by_cases hw:(l axis).val+1=step.L
    · have hwrap:actualHistoryAliasWrap432 step.L axis l=Pi.single axis 1:=by
        funext j
        by_cases hj:j=axis <;> simp [actualHistoryAliasWrap432,Pi.single_apply,hj,hw]
      rw [hwrap]
      exact hSeam k hk axis i
    · have hwrap:actualHistoryAliasWrap432 step.L axis l=0:=by
        funext j
        simp [actualHistoryAliasWrap432,hw]
      rw [hwrap]
      have hz:actualHistoryMomentumTranslate432 k 0=k:=by
        funext j
        simp [actualHistoryMomentumTranslate432]
      rw [hz]

theorem actualHistoryFoldRealSeam432
    (steps:List ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)
    (hS:ActualHistoryRealPoleSafe432 S)(hSeam:ActualHistoryRealUnitSeam432 S)
    (hL:∀step∈steps,1<step.L):
    ActualHistoryRealPoleSafe432 (steps.foldl actualOrdinaryPoleStep S)∧
      ActualHistoryRealUnitSeam432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact ⟨hS,hSeam⟩
  | cons step tail ih=>
    rw [List.foldl_cons]
    apply ih
    · exact actualOrdinaryHistoryRealPoleSafe432 S step hS
    · exact actualOrdinaryHistoryRealUnitSeam432 S step
        (hL step (by simp)) hS hSeam
    · intro t ht
      exact hL t (by simp [ht])

/-- Actual hard-two then arbitrary admitted finite ordinary
history, on every real punctured seam. This is the full covariance
of the actual recursion, not generic covariance period. -/
theorem actualDiagonalHistoryRealSeam432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀step∈steps,1<step.L):
    ActualHistoryRealPoleSafe432 (actualDiagonalHistory steps)∧
      ActualHistoryRealUnitSeam432 (actualDiagonalHistory steps):=
  actualHistoryFoldRealSeam432 steps actualHardTwoPoleSplit
    actualHardHistoryRealPoleSafe432 actualHardHistoryRealUnitSeam432 hL

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryRealSeam432
