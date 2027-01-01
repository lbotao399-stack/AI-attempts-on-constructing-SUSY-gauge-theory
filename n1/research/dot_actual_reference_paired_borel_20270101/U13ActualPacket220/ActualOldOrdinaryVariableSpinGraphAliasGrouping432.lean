import ActualHistoryCumulativeAliasDigit432
/-! Exact original variable spin filter recurrence as printed in
B7ActualVariableSpinHistorySymbolAndPath432: coarse-to-fine ordinary
steps and J−1 at every step. Full punctured graph alias sum with
microscopic kernel k; exact nested alias digit reindex and reflected
box weight h_L(q)^(2m)/L. No analytic regularity or physical
projection equality is inferred at a pole. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinarySpinWidthLiteral432:List ActualOrdinaryHistoryStep→ℕ
  | []=>1
  | s::tail=>s.L*actualOldOrdinarySpinWidthLiteral432 tail

def actualOldOrdinarySpinFilterLiteral432:List ActualOrdinaryHistoryStep→HistMomentum→ℂ
  | [],_=>1
  | s::tail,q=>
    histBox s.L (fun i=>(actualOldOrdinarySpinWidthLiteral432 tail:ℂ)*q i)^(s.J-1)*
      actualOldOrdinarySpinFilterLiteral432 tail q

theorem actualOldOrdinarySpinWidthPos432(steps:List ActualOrdinaryHistoryStep):
    0<actualOldOrdinarySpinWidthLiteral432 steps:=by
  induction steps with
  | nil=>decide
  | cons s tail ih=>exact Nat.mul_pos s.hL ih

def actualOldOrdinarySpinGraphAlias432(steps:List ActualOrdinaryHistoryStep)
    (k:HistMomentum→ℂ)(p:HistMomentum):ℂ:=
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  (∑r:HistAlias M,
    let q:=histAliasMomentum M p r
    (actualOldOrdinarySpinFilterLiteral432 steps q)^2*k q)/(M:ℂ)

theorem actualOldOrdinarySpinGraphAliasGrouping432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (k:HistMomentum→ℂ)(p:HistMomentum):
    actualOldOrdinarySpinGraphAlias432 (s::tail) k p=
      ∑l:HistAlias s.L,(histBox s.L (histAliasMomentum s.L p l)^(s.J-1))^2/(s.L:ℂ)*
        actualOldOrdinarySpinGraphAlias432 tail k (histAliasMomentum s.L p l):=by
  let M:=actualOldOrdinarySpinWidthLiteral432 tail
  let L:=s.L
  let m:=s.J-1
  have hLc:(L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  have hMc:(M:ℂ)≠0:=by exact_mod_cast (actualOldOrdinarySpinWidthPos432 tail).ne'
  let e:HistAlias M×HistAlias L≃HistAlias (L*M):=
    (actualHistAliasDigitEquiv432 M L).trans (Equiv.cast (congrArg HistAlias (Nat.mul_comm M L)))
  have he(a:HistAlias M)(l:HistAlias L):
      histAliasMomentum (L*M) p (e (a,l))=histAliasMomentum M (histAliasMomentum L p l) a:=by
    have hn:=actualHistAliasNestedMomentum432 M L hM hL p a l
    -- Exact finite-index cast preserves each digit.
    have hcast:∀(A B:ℕ)(h:A=B)(x:HistAlias A),
        histAliasMomentum B p ((Equiv.cast (congrArg HistAlias h)) x)=histAliasMomentum A p x:=by
      intro A B h x
      subst B
      rfl
    exact (hcast (M*L) (L*M) (Nat.mul_comm M L) _).trans hn.symm
  have hF(a:HistAlias M)(l:HistAlias L):
      actualOldOrdinarySpinFilterLiteral432 (s::tail) (histAliasMomentum (L*M) p (e (a,l)))=
      histBox L (histAliasMomentum L p l)^m*
        actualOldOrdinarySpinFilterLiteral432 tail
          (histAliasMomentum M (histAliasMomentum L p l) a):=by
    rw [he]
    change histBox L (actualHistScaleUp432 M (histAliasMomentum M (histAliasMomentum L p l) a))^m*_=_
    rw [actualHistNestedLift432 M (actualOldOrdinarySpinWidthPos432 tail),actualHistBoxPeriod432]
  unfold actualOldOrdinarySpinGraphAlias432
  change (∑r:HistAlias (L*M),(actualOldOrdinarySpinFilterLiteral432 (s::tail)
      (histAliasMomentum (L*M) p r))^2*k (histAliasMomentum (L*M) p r))/((L*M:ℕ):ℂ)=_
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  simp_rw [hF,he,mul_pow]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl;intro l _
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  push_cast
  change ((histBox L (histAliasMomentum L p l)^m)^2 *
    (∑x:HistAlias M, actualOldOrdinarySpinFilterLiteral432 tail (histAliasMomentum M (histAliasMomentum L p l) x)^2 * k (histAliasMomentum M (histAliasMomentum L p l) x)))/((L:ℂ)*(M:ℂ)) =
      (histBox L (histAliasMomentum L p l)^m)^2/(L:ℂ) * ((∑x:HistAlias M, actualOldOrdinarySpinFilterLiteral432 tail (histAliasMomentum M (histAliasMomentum L p l) x)^2 * k (histAliasMomentum M (histAliasMomentum L p l) x))/(M:ℂ))
  field_simp [hLc,hMc] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinGraphAliasGrouping432
