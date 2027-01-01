import ActualOrdinaryAliasRootZero432
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import ActualOrdinaryCorrectedTAliasAnalytic432
import Mathlib.Tactic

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

/-! Literal actual T nonprincipal factorization. Remove one common
negative box factor algebraically, unaltered L^-8 complementary
coefficient and both original B_+ and B_- remain in that term. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Elementwise
namespace Step17Source.Occupied.HardTwo

def histF1WithoutBox432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=Matrix.diagonal (histLine step.L k)
def histF2WithoutBox432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    Matrix (HistFace 2) (HistFace 2) ℂ:=Matrix.diagonal (fun I=>∏i∈I.val,histLine step.L k i)

theorem actualHistF1BoxFactor432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    histF1Diag step k=histLocalBoxPower step k • histF1WithoutBox432 step k:=by
  ext i j
  by_cases e:i=j <;> simp [histF1Diag,histFilter,histLocalBoxPower,histF1WithoutBox432,
    Matrix.diagonal_apply,Matrix.smul_apply,e]

theorem actualHistF2BoxFactor432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    histF2Diag step k=histLocalBoxPower step k • histF2WithoutBox432 step k:=by
  ext i j
  by_cases e:i=j <;> simp [histF2Diag,histF2Entry,histF2WithoutBox432,
    Matrix.diagonal_apply,Matrix.smul_apply,e]

def actualTNonprincipalFactor432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (HistFace 2) (HistFace 2) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  let ρ:=S.s k^2*actualRegularHscalar S k
  (1/(step.L:ℂ)^4) •
    (actualRegularHsymbol S k*histD1 k*Matrix.diagonal (S.Gmer k)*
      histF1WithoutBox432 step (-k)*histD1star p)+
  (histLocalBoxPower step k*histLocalBoxPower step (-k)/((step.L:ℂ)^8*ρ)) •
    (histF2WithoutBox432 step (-k)*
      ((O.s p^2*actualRegularHscalar O p) • (1:Matrix (HistFace 2) (HistFace 2) ℂ)-
       (O.s p*actualRegularHscalar O p) •
        (actualRegularHsymbol O p*histD1 p*Matrix.diagonal (O.Ghat p)*histD1star p)))

theorem actualTNonprincipalFactorEq432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L):
    actualTNonprincipalSymbol S step p l=
      histLocalBoxPower step (-(histAliasMomentum step.L p l)) •
        actualTNonprincipalFactor432 S step p l:=by
  unfold actualTNonprincipalSymbol actualTNonprincipalFactor432
  dsimp only
  rw [actualHistF1BoxFactor432,actualHistF2BoxFactor432]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,mul_comm]

theorem actualHistF1WithoutBoxAnalytic432(step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    AnalyticAt ℂ (histF1WithoutBox432 step) p:=by
  unfold histF1WithoutBox432
  exact actualHistDiagonalAnalyticAt432 _ p (fun i=>actualHistLineAnalyticAt432 step.L i p)

theorem actualHistF2WithoutBoxAnalytic432(step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    AnalyticAt ℂ (histF2WithoutBox432 step) p:=by
  unfold histF2WithoutBox432
  apply actualHistDiagonalAnalyticAt432
  intro I
  apply Finset.analyticAt_fun_prod
  intro i _
  exact actualHistLineAnalyticAt432 step.L i p


theorem actualTNonprincipalFactorAnalytic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hkA:ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hkD:S.s (histAliasMomentum step.L p l)≠0)
    (hoA:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) p)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) (histAliasMomentum step.L p l))
    (hh:AnalyticAt ℂ (actualRegularHscalar S) (histAliasMomentum step.L p l))
    (hh0:actualRegularHscalar S (histAliasMomentum step.L p l)≠0)
    (hHo:AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryPoleStep S step)) p)
    (hho:AnalyticAt ℂ (actualRegularHscalar (actualOrdinaryPoleStep S step)) p):
    AnalyticAt ℂ (fun q=>actualTNonprincipalFactor432 S step q l) p:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hk:AnalyticAt ℂ (fun q:HistMomentum=>histAliasMomentum step.L q l) p:=actualHistAliasAnalyticAt432 step.L l p
  have hkNeg:AnalyticAt ℂ (fun q:HistMomentum=>-histAliasMomentum step.L q l) p:=hk.neg
  have hG:=actualHistDiagonalAnalyticAt432 (fun q=>S.Gmer (histAliasMomentum step.L q l)) p
    (fun i=>AnalyticAt.comp (g:=fun q:HistMomentum=>S.Gmer q i) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) (actualHistoryGmerAnalyticAt432 S k hkA hkD i) hk)
  have hF1:AnalyticAt ℂ (fun q=>histF1WithoutBox432 step (-(histAliasMomentum step.L q l))) p:=
    AnalyticAt.comp (g:=histF1WithoutBox432 step) (f:=fun q:HistMomentum=>-histAliasMomentum step.L q l) (actualHistF1WithoutBoxAnalytic432 step (-k)) hkNeg
  have hDm:=actualHistD1AnalyticAt432 p
  have hDsharp:=actualHistD1starAnalyticAt432 p
  have hGm:=actualHistDiagonalAnalyticAt432 (fun q=>O.Ghat q) p
    (fun i=>actualHistoryGhatAnalyticAt432 O p hoA i)
  have hl:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hcoef:AnalyticAt ℂ (fun q=>histLocalBoxPower step (histAliasMomentum step.L q l)*
    histLocalBoxPower step (-(histAliasMomentum step.L q l))/
      ((step.L:ℂ)^8*(S.s (histAliasMomentum step.L q l)^2*
        actualRegularHscalar S (histAliasMomentum step.L q l)))) p:=by
    unfold histLocalBoxPower
    apply AnalyticAt.div
    · exact ((AnalyticAt.comp (g:=histBox step.L) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) (actualHistBoxAnalyticAt432 step.L k) hk).pow step.J).mul
        ((AnalyticAt.comp (g:=histBox step.L) (f:=fun q:HistMomentum=>-histAliasMomentum step.L q l) (actualHistBoxAnalyticAt432 step.L (-k)) hkNeg).pow step.J)
    · exact analyticAt_const.mul ((((AnalyticAt.comp (g:=S.s) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) hkA.s hk).pow 2)).mul (AnalyticAt.comp (g:=actualRegularHscalar S) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) hh hk))
    · exact mul_ne_zero (pow_ne_zero _ hl) (mul_ne_zero (pow_ne_zero _ hkD) hh0)
  unfold actualTNonprincipalFactor432
  apply AnalyticAt.add
  · apply actualHistMatrixSmulAnalyticAt432 _ _ p analyticAt_const
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hDsharp
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hF1
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hG
    exact actualHistoryMatrixMulAnalyticAt432 _ _ p (AnalyticAt.comp (g:=actualRegularHsymbol S) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) hH hk)
      (AnalyticAt.comp (g:=histD1) (f:=fun q:HistMomentum=>histAliasMomentum step.L q l) (actualHistD1AnalyticAt432 k) hk)
  · apply actualHistMatrixSmulAnalyticAt432 _ _ p hcoef
    apply actualHistoryMatrixMulAnalyticAt432 _ _ p
      (AnalyticAt.comp (g:=histF2WithoutBox432 step) (f:=fun q:HistMomentum=>-histAliasMomentum step.L q l) (actualHistF2WithoutBoxAnalytic432 step (-k)) hkNeg)
    apply AnalyticAt.sub
    · exact actualHistMatrixSmulAnalyticAt432 _ _ p ((hoA.s.pow 2).mul hho) analyticAt_const
    · apply actualHistMatrixSmulAnalyticAt432 _ _ p (hoA.s.mul hho)
      apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hDsharp
      apply actualHistoryMatrixMulAnalyticAt432 _ _ p _ hGm
      exact actualHistoryMatrixMulAnalyticAt432 _ _ p hHo hDm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistF1BoxFactor432
#print axioms Step17Source.Occupied.HardTwo.actualHistF2BoxFactor432
#print axioms Step17Source.Occupied.HardTwo.actualTNonprincipalFactorEq432
#print axioms Step17Source.Occupied.HardTwo.actualHistF1WithoutBoxAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualHistF2WithoutBoxAnalytic432

#print axioms Step17Source.Occupied.HardTwo.actualTNonprincipalFactorAnalytic432

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Elementwise ContDiff
namespace Step17Source.Occupied.HardTwo

theorem actualTNonprincipalAllOrder432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)
    (hkA:ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L 0 l))
    (hkD:S.s (histAliasMomentum step.L 0 l)≠0)
    (hoA:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) 0)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) (histAliasMomentum step.L 0 l))
    (hh:AnalyticAt ℂ (actualRegularHscalar S) (histAliasMomentum step.L 0 l))
    (hh0:actualRegularHscalar S (histAliasMomentum step.L 0 l)≠0)
    (hHo:AnalyticAt ℂ (actualRegularHsymbol (actualOrdinaryPoleStep S step)) 0)
    (hho:AnalyticAt ℂ (actualRegularHscalar (actualOrdinaryPoleStep S step)) 0)
    (i j:HistFace 2)(n:ℕ)(hn:n<step.J):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>actualTNonprincipalSymbol S step p l i j) 0=0:=by
  have hReg:=actualTNonprincipalFactorAnalytic432 S step 0 l hkA hkD hoA hH hh hh0 hHo hho
  have hE:AnalyticAt ℂ (fun p=>actualTNonprincipalFactor432 S step p l i j) 0:=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hReg i) j
  have he:(fun p:HistMomentum=>actualTNonprincipalSymbol S step p l i j)=
      (fun p:HistMomentum=>histBox step.L (-(histAliasMomentum step.L p l))^step.J*
        actualTNonprincipalFactor432 S step p l i j):=by
    funext p
    have he:=congrArg (fun A:Matrix (HistFace 2) (HistFace 2) ℂ=>A i j)
      (actualTNonprincipalFactorEq432 S step p l)
    simpa [histLocalBoxPower,Matrix.smul_apply] using he
  rw [he]
  exact (actualNonprincipalBoxRegularProduct432 step l hl step.J n hn
    (fun _=>0) _ contDiffAt_const hE.contDiffAt).2

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTNonprincipalAllOrder432
