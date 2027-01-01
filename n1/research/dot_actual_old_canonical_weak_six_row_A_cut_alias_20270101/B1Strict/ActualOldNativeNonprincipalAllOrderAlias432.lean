import ActualOrdinaryAliasRootZero432
import ActualOrdinaryA0RegularFactorsAnalytic432
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-! Actual original literal centered box alias zero to all mixed
orders below the original convolution count. This is a receipt
for the true histBox and both analytic signs. It does not infer
a bound for a meromorphic nonprincipal factor without smoothness. -/
noncomputable section
open scoped BigOperators ContDiff
namespace Step17Source.Occupied.HardTwo

private theorem actualAllOrderPowerZero432 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E→ℂ)
    (hf:ContDiff ℂ ∞ f)(x:E)(hx:f x=0)(m n:ℕ)(hn:n<m):
    iteratedFDeriv ℂ n (fun y=>f y^m) x=0:=by
  induction m generalizing n with
  | zero=>omega
  | succ m ih=>
    rw [show (fun y=>f y^(m+1))=(fun y=>f y^m*f y) by funext y; rw [pow_succ]]
    have h:=norm_iteratedFDeriv_mul_le (hf.pow m) hf x (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have sumzero : (∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ)*‖iteratedFDeriv ℂ i (fun y=>f y^m) x‖*
        ‖iteratedFDeriv ℂ (n-i) f x‖)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      have hle:i≤n:=by simpa using Finset.mem_range.mp hi
      by_cases hip:i<m
      · rw [ih i hip,norm_zero,mul_zero,zero_mul]
      · have he:i=n:=by omega
        rw [he,Nat.sub_self, norm_iteratedFDeriv_zero, hx,norm_zero,mul_zero]
    rw [sumzero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem actualHistBoxAliasSmooth432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L) :
    ContDiff ℂ ∞ (fun p:HistMomentum=>histBox step.L (histAliasMomentum step.L p l)) ∧
    ContDiff ℂ ∞ (fun p:HistMomentum=>histBox step.L (-(histAliasMomentum step.L p l))) := by
  unfold histBox histAliasMomentum
  constructor <;> apply contDiff_prod <;> intro i _
  · apply ContDiff.div_const
    apply ContDiff.sum
    intro j _
    fun_prop
  · apply ContDiff.div_const
    apply ContDiff.sum
    intro j _
    fun_prop

theorem actualNonprincipalBoxAllOrder432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)(m n:ℕ)(hn:n<m):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (histAliasMomentum step.L p l)^m) 0=0 ∧
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (-(histAliasMomentum step.L p l))^m) 0=0 := by
  obtain ⟨ha,hb⟩:=actualHistBoxAliasSmooth432 step l
  obtain ⟨za,zb⟩:=actualNonprincipalBoxZero step l hl
  exact ⟨actualAllOrderPowerZero432 _ ha 0 za m n hn,
    actualAllOrderPowerZero432 _ hb 0 zb m n hn⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxAliasSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalBoxAllOrder432

noncomputable section
open scoped BigOperators ContDiff
namespace Step17Source.Occupied.HardTwo
open Filter Topology Set

private theorem actualAllOrderZeroMul432 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f g : E→ℂ)
    (x:E)(n:ℕ)(hf:ContDiff ℂ ∞ f)(hg:ContDiffAt ℂ n g x)
    (hz:∀i≤n,iteratedFDeriv ℂ i f x=0):
    iteratedFDeriv ℂ n (fun y=>f y*g y) x=0:=by
  obtain ⟨s,hs,hx,hgOn⟩:=hg.contDiffOn' le_rfl (by simp)
  have hfn:ContDiff ℂ n f:=hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hF:ContDiffOn ℂ n f s:=hfn.contDiffOn
  have hgs:ContDiffOn ℂ n g s:=by simpa using hgOn
  have h:=norm_iteratedFDerivWithin_mul_le hF hgs hs.uniqueDiffOn hx (show (n:ℕ∞ω)≤n by rfl)
  have hsum:(∑i∈Finset.range (n+1),(n.choose i:ℝ)*
      ‖iteratedFDerivWithin ℂ i f s x‖*‖iteratedFDerivWithin ℂ (n-i) g s x‖)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    have hi':i≤n:=by simpa using Finset.mem_range.mp hi
    have hfi:ContDiffAt ℂ i f x:=(hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).contDiffAt
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfi hx,hz i hi',norm_zero,mul_zero,zero_mul]
  rw [hsum,iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hfn.contDiffAt.mul hg) hx] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- Actual nonprincipal filter times any true regular factor on the same
alias. Smoothness of the actual factor must be supplied; in particular
this is not applicable to the principal singular X_0 without removal. -/
theorem actualNonprincipalBoxRegularProduct432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)(m n:ℕ)(hn:n<m)
    (g h:HistMomentum→ℂ)(hg:ContDiffAt ℂ n g 0)(hh:ContDiffAt ℂ n h 0):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (histAliasMomentum step.L p l)^m*g p) 0=0 ∧
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (-(histAliasMomentum step.L p l))^m*h p) 0=0 := by
  obtain ⟨ha,hb⟩:=actualHistBoxAliasSmooth432 step l
  refine ⟨actualAllOrderZeroMul432 _ _ 0 n (ha.pow m) hg ?_,
    actualAllOrderZeroMul432 _ _ 0 n (hb.pow m) hh ?_⟩
  · intro i hi
    exact (actualNonprincipalBoxAllOrder432 step l hl m i (hi.trans_lt hn)).1
  · intro i hi
    exact (actualNonprincipalBoxAllOrder432 step l hl m i (hi.trans_lt hn)).2

/-- In particular actual original h_L^J times histLine on each true
signed gauge/transport alias carries no lower mixed Taylor moment. -/
theorem actualNonprincipalFilterAllOrder432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)(n:ℕ)(hn:n<step.J)
    (i:Fin 4):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histFilter step.L step.J (histAliasMomentum step.L p l) i) 0=0 ∧
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histFilterStar step.L step.J (histAliasMomentum step.L p l) i) 0=0 := by
  have ha:ContDiff ℂ ∞ (fun p:HistMomentum=>histLine step.L (histAliasMomentum step.L p l) i):=by
    unfold histLine histAliasMomentum
    apply ContDiff.sum
    intro j _
    fun_prop
  have hb:ContDiff ℂ ∞ (fun p:HistMomentum=>histLine step.L (-(histAliasMomentum step.L p l)) i):=by
    unfold histLine histAliasMomentum
    apply ContDiff.sum
    intro j _
    fun_prop
  unfold histFilterStar histFilter
  exact actualNonprincipalBoxRegularProduct432 step l hl step.J n hn _ _
    (ha.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt
    (hb.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalBoxRegularProduct432
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalFilterAllOrder432

noncomputable section
open scoped BigOperators Matrix ContDiff
namespace Step17Source.Occupied.HardTwo

/-- Literal A0 nonprincipal entry with the actual common negative
convolution factor removed. No division by that factor is introduced. -/
def actualA0NonprincipalFactor432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i j:Fin 4):ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  (if i=j then S.Gmer k i*histLine step.L (-k) i*O.s p/
      ((step.L:ℂ)^4*O.Ghat p i) else 0)+
    histQ k i*
      (histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
          ((step.L:ℂ)^4*O.Ghat p i))*
    histQstar p j/(O.Ghat p j*actualRegularHscalar O p)

theorem actualA0NonprincipalFactorEq432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i j:Fin 4):
    actualA0NonprincipalSymbol S step p l i j=
      histBox step.L (-(histAliasMomentum step.L p l))^step.J*
        actualA0NonprincipalFactor432 S step p l i j:=by
  by_cases h:i=j <;>
    simp [actualA0NonprincipalSymbol,actualA0NonprincipalFactor432,
      histFilterStar,histFilter,histLocalBoxPower,h,div_eq_mul_inv] <;> ring

theorem actualA0NonprincipalFactorAnalytic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0)
    (hm:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) (-p))
    (hb:(actualOrdinaryPoleStep S step).b p*(actualOrdinaryPoleStep S step).b (-p)≠0)
    (ha:∀i,(actualOrdinaryPoleStep S step).a p i≠0)
    (hg:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hh:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hv:histVregular S step p≠0)(i j:Fin 4):
    AnalyticAt ℂ (fun q=>actualA0NonprincipalFactor432 S step q l i j) p:=by
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  have hO:=actualOrdinaryPoleStepAnalyticAt432 S step p h0 hA hD
  have hH:=actualRegularHistoryHscalarAnalyticAt432 O p hO hm hb ha hg
  have hV:=actualA0VregularAnalyticAt432 S step p h0 hA hD
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hG (i:Fin 4):AnalyticAt ℂ (fun q=>O.Ghat q i) p:=
    actualHistoryGhatAnalyticAt432 O p hO i
  have hEnd (j:Fin 4):AnalyticAt ℂ (fun q=>histQstar q j/
      (O.Ghat q j*actualRegularHscalar O q)) p:=
    (actualHistQStarAnalyticAt432 j p).div ((hG j).mul hH) (mul_ne_zero (hg j) hh)
  have hk:=actualHistAliasAnalyticAt432 step.L l p
  have hmem:l∈Finset.univ.erase (histPrincipalAlias step.L step.hL):=
    Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩
  have hM:AnalyticAt ℂ (fun q=>histMeanGmer S (histAliasMomentum step.L q l)) p :=
    AnalyticAt.comp (g:=histMeanGmer S) (f:=fun q=>histAliasMomentum step.L q l)
      (actualA0MeanGmerAnalyticAt432 S k (hA l hmem) (hD l hmem)) hk
  have hGi:AnalyticAt ℂ (fun q=>S.Gmer (histAliasMomentum step.L q l) i) p:=
    AnalyticAt.comp (g:=fun q=>S.Gmer q i) (f:=fun q=>histAliasMomentum step.L q l)
      (actualHistoryGmerAnalyticAt432 S k (hA l hmem) (hD l hmem) i) hk
  have hLine:AnalyticAt ℂ (fun q=>histLine step.L (histAliasMomentum step.L q l) i) p:=
    AnalyticAt.comp (g:=fun q=>histLine step.L q i) (f:=fun q=>histAliasMomentum step.L q l)
      (actualHistLineAnalyticAt432 step.L i k) hk
  have hLineNeg:AnalyticAt ℂ (fun q=>histLine step.L (-(histAliasMomentum step.L q l)) i) p:=
    AnalyticAt.comp (g:=fun q=>histLine step.L q i) (f:=fun q=> -histAliasMomentum step.L q l)
      (actualHistLineAnalyticAt432 step.L i (-k)) hk.neg
  have h1:AnalyticAt ℂ (fun q=>histMeanGmer S (histAliasMomentum step.L q l)/
      ((step.L:ℂ)^2*histVregular S step q)-
      S.Gmer (histAliasMomentum step.L q l) i*
      histLine step.L (histAliasMomentum step.L q l) i*
      histLine step.L (-(histAliasMomentum step.L q l)) i/
      ((step.L:ℂ)^4*O.Ghat q i)) p:=
      (hM.div (analyticAt_const.mul hV) (mul_ne_zero (pow_ne_zero _ hL) hv)).sub
      (((hGi.mul hLine).mul hLineNeg).div
        (analyticAt_const.mul (hG i)) (mul_ne_zero (pow_ne_zero _ hL) (hg i)))
  have hz:AnalyticAt ℂ (fun q=>histQ (histAliasMomentum step.L q l) i*
      (histMeanGmer S (histAliasMomentum step.L q l)/((step.L:ℂ)^2*histVregular S step q)-
       S.Gmer (histAliasMomentum step.L q l) i*histLine step.L (histAliasMomentum step.L q l) i*
       histLine step.L (-(histAliasMomentum step.L q l)) i/((step.L:ℂ)^4*O.Ghat q i))*
      (histQstar q j/(O.Ghat q j*actualRegularHscalar O q))) p:=
      ((AnalyticAt.comp (g:=fun q=>histQ q i) (f:=fun q=>histAliasMomentum step.L q l)
      (actualHistQAnalyticAt432 i k) hk).mul h1).mul (hEnd j)
  have hd:AnalyticAt ℂ (fun q=>S.Gmer (histAliasMomentum step.L q l) i*
      histLine step.L (-(histAliasMomentum step.L q l)) i*O.s q/
      ((step.L:ℂ)^4*O.Ghat q i)) p:=
      ((hGi.mul hLineNeg).mul hO.s).div
        (analyticAt_const.mul (hG i)) (mul_ne_zero (pow_ne_zero _ hL) (hg i))
  by_cases hij:i=j
  · convert hd.add hz using 1
    funext q
    simp only [actualA0NonprincipalFactor432,if_pos hij,Pi.add_apply,mul_div_assoc,O]
  · convert hz using 1
    funext q
    simp only [actualA0NonprincipalFactor432,if_neg hij,zero_add,mul_div_assoc,O]

theorem actualA0NonprincipalAllOrder432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L 0))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L 0 l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L 0 l)≠0)
    (hm:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) (-0))
    (hb:(actualOrdinaryPoleStep S step).b 0*(actualOrdinaryPoleStep S step).b (-0)≠0)
    (ha:∀i,(actualOrdinaryPoleStep S step).a 0 i≠0)
    (hg:∀i,(actualOrdinaryPoleStep S step).Ghat 0 i≠0)
    (hh:actualRegularHscalar (actualOrdinaryPoleStep S step) 0≠0)
    (hv:histVregular S step 0≠0)(i j:Fin 4)(n:ℕ)(hn:n<step.J):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>actualA0NonprincipalSymbol S step p l i j) 0=0:=by
  have hReg:=actualA0NonprincipalFactorAnalytic432 S step 0 l hl h0 hA hD hm hb ha hg hh hv i j
  have he:(fun p:HistMomentum=>actualA0NonprincipalSymbol S step p l i j)=
      (fun p:HistMomentum=>histBox step.L (-(histAliasMomentum step.L p l))^step.J*
        actualA0NonprincipalFactor432 S step p l i j):=by
    funext p
    exact actualA0NonprincipalFactorEq432 S step p l i j
  rw [he]
  exact (actualNonprincipalBoxRegularProduct432 step l hl step.J n hn
    (fun _=>0) _ contDiffAt_const hReg.contDiffAt).2

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0NonprincipalFactorEq432
#print axioms Step17Source.Occupied.HardTwo.actualA0NonprincipalFactorAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualA0NonprincipalAllOrder432
