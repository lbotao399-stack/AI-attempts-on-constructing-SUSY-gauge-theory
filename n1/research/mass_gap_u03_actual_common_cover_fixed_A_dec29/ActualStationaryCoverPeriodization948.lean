import XuGap.ActualStationaryCoverGenericGroup948
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The character-free periodization is a homomorphism on the
true unperiodized cover. The finite root sum below is used for
absolute summability only; no volume count enters the weighted
cover product bound. -/
noncomputable section
namespace XuGap.ActualStationaryCoverPeriodization948
open scoped BigOperators

open XuGap.ActualStationaryCoverGenericGroup948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
  [NormedRing A] [CompleteSpace A]

def period (shift:I→L→I) (F:I→L→A) (x y:I):A:=
  ∑' r:L,if shift x r=y then F x r else 0

def prodCover (shift:I→L→I) (F G:I→L→A) (x:I) (d:L):A:=
  grouped (fun p=>F x p.1*G (shift x p.1) p.2) d

omit [Fintype I] [AddCommGroup L] [CompleteSpace A] in
theorem cut_summable (shift:I→L→I) (F:I→L→A)
    (hF:∀x,Summable (fun r:L=>‖F x r‖)) (x y:I):
    Summable (fun r:L=>‖if shift x r=y then F x r else 0‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hF x)
  intro r
  split <;> simp [norm_nonneg]

theorem period_product (shift:I→L→I)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (F G:I→L→A) (hF:∀x,Summable (fun r:L=>‖F x r‖))
    (hG:∀x,Summable (fun r:L=>‖G x r‖)) (x y:I):
    (∑ v:I,period shift F x v*period shift G v y)=period shift (prodCover shift F G) x y:=by
  let f(u v:I)(r:L):A:=if shift u r=v then F u r else 0
  let g(u v:I)(r:L):A:=if shift u r=v then G u r else 0
  let D(p:L×L):A:=if shift x (p.1+p.2)=y then F x p.1*G (shift x p.1) p.2 else 0
  have hp(v:I):Summable (fun p:L×L=>f x v p.1*g v y p.2):=
    summable_mul_of_summable_norm (cut_summable shift F hF x v) (cut_summable shift G hG v y)
  have hb(v:I):period shift F x v*period shift G v y=∑'p:L×L,f x v p.1*g v y p.2:=by
    change (∑' r,f x v r)*(∑' r,g v y r)=_
    exact (Summable.of_norm (cut_summable shift F hF x v)).tsum_mul_tsum
      (Summable.of_norm (cut_summable shift G hG v y)) (hp v)
  have he(p:L×L): (∑ v:I,f x v p.1*g v y p.2)=D p:=by
    rw [Finset.sum_eq_single (shift x p.1)]
    · unfold f g D
      rw [if_pos rfl,hshift]
      split_ifs <;> simp
    · intro v _ hv
      unfold f
      rw [if_neg (Ne.symm hv),zero_mul]
    · simp
  have hD:Summable D:=by
    have h:=summable_sum (s:=Finset.univ) (fun v _=>hp v)
    simpa only [he] using h
  simp_rw [hb,←Summable.tsum_finsetSum (fun v _=>hp v),he]
  let E(p:L×L):A:=if shift x p.1=y then F x p.2*G (shift x p.2) (p.1-p.2) else 0
  have hDE:D=E ∘ sumPair:=by
    funext p
    rcases p with ⟨r,s⟩
    simp [D,E,sumPair,add_comm]
  have hE:Summable E:=sumPair.summable_iff.mp (hDE ▸ hD)
  change (∑' p,D p)=_
  rw [hDE]
  change (∑' p,E (sumPair p))=_
  rw [sumPair.tsum_eq,hE.tsum_prod]
  unfold period prodCover grouped
  apply tsum_congr
  intro d
  by_cases hd:shift x d=y
  · simp [E,hd]
  · simp [E,hd]

end XuGap.ActualStationaryCoverPeriodization948
end
#print axioms XuGap.ActualStationaryCoverPeriodization948.period_product
