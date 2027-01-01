import ActualOrdinaryA0ComplexCellSeam432
import ActualHistoryEvenMetric432

/-! Actual A0 ordinary reality, including true centered negative
alias permutation. Complex analytic symbols use reversal p→−p,
entrywise conjugation only on real momentum. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0MeanGmerReal432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hp:ActualHistoryRealPositiveSplit432 S p)(hs:S.s p≠0):
    star (histMeanGmer S p)=histMeanGmer S p:=by
  unfold histMeanGmer
  rw [star_div₀,star_sum]
  norm_num only [star_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨x,hx,he⟩:=actualHistoryGmerPositive432 S p hp hs i
  simp [he]

theorem actualA0MerWeightDenEven432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (hEven:ActualHistoryEvenSplit432 S):
    actualA0MerWeightDen432 S step (-p)=actualA0MerWeightDen432 S step p:=by
  let E:=actualOrdinaryNegativeAliasEquiv432 step
  unfold actualA0MerWeightDen432
  rw [←Equiv.sum_comp E (fun l=>let k:=histAliasMomentum step.L (-p) l;
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k)]
  apply Finset.sum_congr rfl
  intro l _
  have hAlias:histAliasMomentum step.L (-p) (E l)=-(histAliasMomentum step.L p l):=
    actualOrdinaryNegativeAliasMomentum step hodd p l
  dsimp only
  rw [hAlias]
  simp only [neg_neg,histMeanGmer,actualHistoryEvenGmer432 S hEven]
  ring

theorem actualA0MerWeightDenReal432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hpun:ActualHistoryRealPuncture432 p)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S):
    star (actualA0MerWeightDen432 S step p)=actualA0MerWeightDen432 S step p:=by
  unfold actualA0MerWeightDen432
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro l _
  let k:=histAliasMomentum step.L p l
  have hk:=actualA0AliasPuncture432 step p hp hpun l
  have hb:histLocalBoxPower step (-k)=star (histLocalBoxPower step k):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L k hk.1]
    simp
  have hm:=actualA0MeanGmerReal432 S k
    (hPos k (actualHistoryAliasRealCube432 step.L step.hL p hp l)) (hPole k hk)
  change star (histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k)=
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k
  rw [star_mul',star_mul',hm,hb,star_star]
  ring

theorem actualA0MerWeightReality432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (l:HistAlias step.L)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hEven:ActualHistoryEvenSplit432 S):
    actualA0MerWeight432 S step (-p) (actualOrdinaryNegativeAlias step l)=
      star (actualA0MerWeight432 S step p l):=by
  let k:=histAliasMomentum step.L p l
  have hk:=actualA0AliasPuncture432 step p hp hpun l
  unfold actualA0MerWeight432
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l]
  dsimp only
  rw [neg_neg,actualA0MerWeightDenEven432 S step hodd p hEven,star_div₀,star_mul',
    actualA0MerWeightDenReal432 S step p hp hpun hPole hPos]
  have hb:histLocalBoxPower step (-k)=star (histLocalBoxPower step k):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L k hk.1]
    simp
  rw [hb,star_star,actualA0MeanGmerReal432 S k
    (hPos k (actualHistoryAliasRealCube432 step.L step.hL p hp l)) (hPole k hk)]
  simp only [histMeanGmer,actualHistoryEvenGmer432 S hEven]
  rfl

theorem actualA0MerSplitReality432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(hκ:0<step.κ)
    (p:HistMomentum)(l:HistAlias step.L)(hp:ActualHistoryRealCube432 p)
    (hpun:ActualHistoryRealPuncture432 p)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hEven:ActualHistoryEvenSplit432 S):
    actualA0MerSplit432 S step (-p) (actualOrdinaryNegativeAlias step l)=
      (actualA0MerSplit432 S step p l).map star:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hk:=actualA0AliasPuncture432 step p hp hpun l
  have hOE:=actualOrdinaryEvenSplitStep432 S step hEven hodd
  have hOP:=actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos p hp
  have hOS:=actualOrdinaryHistoryRealPoleSafe432 S step hPole p hpun
  have hf (i:Fin 4):star (S.Gmer k i)=S.Gmer k i:=by
    obtain ⟨x,hx,hx'⟩:=actualHistoryGmerPositive432 S k
      (hPos k (actualHistoryAliasRealCube432 step.L step.hL p hp l)) (hPole k hk) i
    simp [hx']
  have ho (i:Fin 4):star (O.Gmer p i)=O.Gmer p i:=by
    obtain ⟨x,hx,hx'⟩:=actualHistoryGmerPositive432 O p hOP hOS i
    simp [hx']
  have hRhoEven:actualHistoryMerRho432 O (-p)=actualHistoryMerRho432 O p:=by
    unfold actualHistoryMerRho432 histQstar
    simp only [neg_neg,actualHistoryEvenGmer432 O hOE]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hRhoReal:star (actualHistoryMerRho432 O p)=actualHistoryMerRho432 O p:=by
    unfold actualHistoryMerRho432
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_div₀,star_mul',ho i,←actualHistQStarReal432 p hpun.1 i,
      actualHistQStarReal432 p hpun.1 i,star_star]
    ring
  ext i j
  unfold actualA0MerSplit432 actualHistRankOneK432 actualA0MerLambda432
  rw [actualA0MerWeightReality432 S step hodd p l hp hpun hPole hPos hEven,
    actualOrdinaryNegativeAliasMomentum step hodd p l]
  dsimp only [k,O] at hf ho hRhoEven hRhoReal
  simp only [Matrix.map_apply,star_add,star_mul',star_sub,star_div₀,star_inv₀,
    hf,ho,hRhoEven,hRhoReal,actualHistoryEvenGmer432 S hEven,
    actualHistoryEvenGmer432 (actualOrdinaryPoleStep S step) hOE,star_natCast,star_pow]
  rw [←actualHistQStarReal432 k hk.1 i,←actualHistQStarReal432 p hpun.1 i]
  simp only [histFilterStar,histQstar,neg_neg]
  have hkn:∀j,((-k) j).im=0:=by intro j; simpa only [Pi.neg_apply,Complex.neg_im,neg_eq_zero] using (hk.1 j)
  have hpn:∀j,((-p) j).im=0:=by intro j; simp [hpun.1 j]
  have hfilter:star (histFilter step.L step.J (-k) i)=histFilter step.L step.J k i:=by
    rw [←actualHistFilterConj432 step.L step.J (-k) hkn i]
    simp [histFilterStar]
  have hqneg:star (histQ (-p) j)=histQ p j:=by
    rw [←actualHistQStarReal432 (-p) hpn j]
    simp [histQstar]
  dsimp only [k] at hfilter
  rw [hfilter,hqneg]
  by_cases h:i=j <;> simp [h,ho,k]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0MerSplitReality432
