import OriginalActualInverseWordResolventRate432
import Mathlib.Tactic
/-! Literal full mixed selected inverse word sum. Every positive-order
term gains t/(1+u)^2, with fixed-order absolute word sum. -/
noncomputable section
namespace XuGap.OriginalActualInverseMixedExpBudget432
open Matrix
open scoped BigOperators
open OriginalActualOrderedInverseWords432 OriginalActualOrderedInverseCounts432
 OriginalActualInverseWordWeighted432 OriginalActualInverseWordResolventRate432
variable {M:Type*} {G:Type} [Fintype G] [DecidableEq G]

theorem actual_word_sum_abs (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)
    (W:List (Bool×Word M))(x y:G):
    |wordSum A Q W x y|≤(W.map fun p=>|evalWord A Q p.2 x y|).sum:=by
  induction W with
  | nil=>simp [wordSum]
  | cons p W ih=>
    change |signed p.1 (evalWord A Q p.2) x y+wordSum A Q W x y|≤
      |evalWord A Q p.2 x y|+(W.map fun p=>|evalWord A Q p.2 x y|).sum
    have h:|signed p.1 (evalWord A Q p.2) x y|=|evalWord A Q p.2 x y|:=by cases p.1 <;> simp [signed]
    exact (abs_add_le _ _).trans (add_le_add h.le ih)

omit [Fintype G] [DecidableEq G] in
theorem list_sum_map_mono_real {X:Type*}(W:List X)(f h:X→ℝ)(hle:∀p∈W,f p≤h p):
    (W.map f).sum≤(W.map h).sum:=by
  induction W with
  | nil=>simp
  | cons p W ih=>exact add_le_add (hle p List.mem_cons_self) (ih fun q hq=>hle q (List.mem_cons_of_mem _ hq))

omit [Fintype G] [DecidableEq G] in
theorem list_sum_map_scale_real {X:Type*}(W:List X)(f:X→ℝ)(C:ℝ):
    (W.map fun p=>f p*C).sum=(W.map f).sum*C:=by
  induction W with
  | nil=>simp
  | cons p W ih=>simp only [List.map_cons,List.sum_cons,ih,add_mul]

theorem actual_full_mixed_inverse_exponential (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ B K t T S u:ℝ)(l:List M)(hl:l≠[])
    (hρ:0≤ρ)(hB:0≤B)(hK:0≤K)(ht:0≤t)(ht1:t≤1)(hT:0≤T)(hS:0≤S)(hu:0≤u)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)(hdiag:∀x,d x x=0)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hA:∀p,p≠[]→p.length≤l.length→∀x y,|A p x y|≤K*t*τ x^p.length*Real.exp (-((l.length:ℝ)+2)*ρ*d x y))
    (hQ:∀x y,|Q x y|≤B/(1+u)*Real.exp (-((l.length:ℝ)+2)*ρ*d x y))
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S)(x y:G):
    |wordSum A Q (inverseWords l) x y|≤
      (((inverseWords l).map fun p=>chainPrice B K 1 T S p.2).sum)*
      (t/(1+u)^2*τ x^l.length*Real.exp (-ρ*d x y)):=by
  have htau:=hτ x
  have hu':0<1+u:=by linarith
  let C:=t/(1+u)^2*τ x^l.length*Real.exp (-ρ*d x y)
  have hp (p:Bool×Word M)(hp:p∈inverseWords l):
      |evalWord A Q p.2 x y|≤chainPrice B K 1 T S p.2*C:=by
    obtain ⟨hgood,hm,hcount⟩:=actual_inverse_word_counts l p hp
    have he:=actual_inverse_word_entry_budget A Q d τ ρ (B/(1+u)) K t T S l.length
      hρ (div_nonneg hB hu'.le) hK ht hT hS hτ hd hdiag hmove htri hA hQ hShell
      p.2 hgood hm.le x y
    rw [hm] at he
    have hrate:=actual_positive_word_resolvent_rate B K t T S u hB hK ht ht1 hT hS hu l hl p hp
    apply he.trans
    calc
      _≤(chainPrice B K 1 T S p.2*t/(1+u)^2)*τ x^l.length*Real.exp (-ρ*d x y):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate (pow_nonneg htau _)) (Real.exp_nonneg _)
      _=_:=by dsimp [C];ring
  calc
    _≤((inverseWords l).map fun p=>|evalWord A Q p.2 x y|).sum:=actual_word_sum_abs _ _ _ _ _
    _≤((inverseWords l).map fun p=>chainPrice B K 1 T S p.2*C).sum:=list_sum_map_mono_real _ _ _ hp
    _=_:=list_sum_map_scale_real _ _ _

end XuGap.OriginalActualInverseMixedExpBudget432
#print axioms XuGap.OriginalActualInverseMixedExpBudget432.actual_word_sum_abs
#print axioms XuGap.OriginalActualInverseMixedExpBudget432.list_sum_map_mono_real
#print axioms XuGap.OriginalActualInverseMixedExpBudget432.list_sum_map_scale_real
#print axioms XuGap.OriginalActualInverseMixedExpBudget432.actual_full_mixed_inverse_exponential
