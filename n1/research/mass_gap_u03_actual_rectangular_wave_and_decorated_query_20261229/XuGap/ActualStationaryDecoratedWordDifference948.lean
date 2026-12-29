import XuGap.ActualStationaryFixedPeriodOrderedDifference948
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Original Regions (2),(3). Each actual signed slot has its own
complete open/send/accept choices, before the joint matching validity
test. Both reads use the same ordered signed labels. The one
distinguished changed numerical kernel gives a single polynomial
slot factor; no repeated partner/cardinality multiplier. -/
noncomputable section
namespace XuGap.ActualStationaryDecoratedWordDifference948
open XuGap.ActualStationaryFixedPeriodOrderedDifference948
variable {A:Type*} [NormedRing A]

abbrev W := List (A×A)
def pCost (l:List (W (A:=A))):ℝ:=(l.map (fun q=>‖pProduct q‖)).sum
def dCost (l:List (W (A:=A))):ℝ:=(l.map (fun q=>‖pProduct q-aProduct q‖)).sum
def rowP (r:W (A:=A)):ℝ:=(r.map (fun x=>‖x.1‖)).sum
def rowA (r:W (A:=A)):ℝ:=(r.map (fun x=>‖x.2‖)).sum
def rowD (r:W (A:=A)):ℝ:=(r.map (fun x=>‖x.1-x.2‖)).sum

theorem costs_nonneg (l:List (W (A:=A))):0≤pCost l ∧ 0≤dCost l:=by
  induction l with
  | nil=>simp [pCost,dCost]
  | cons x l ih=>
    simp only [pCost,dCost,List.map_cons,List.sum_cons] at *
    exact ⟨add_nonneg (norm_nonneg _) ih.1,add_nonneg (norm_nonneg _) ih.2⟩

theorem prepend_P (x:A×A) (l:List (W (A:=A))):
    pCost (l.map (List.cons x))≤‖x.1‖*pCost l:=by
  induction l with
  | nil=>simp [pCost]
  | cons q l ih=>
    simp only [pCost,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add]
    exact add_le_add (norm_mul_le _ _) ih

theorem prepend_D (x:A×A) (l:List (W (A:=A))):
    dCost (l.map (List.cons x)) ≤ ‖x.1-x.2‖*pCost l+‖x.2‖*dCost l:=by
  induction l with
  | nil=>simp [pCost,dCost]
  | cons q l ih=>
    have h: pProduct (x::q)-aProduct (x::q)=
        (x.1-x.2)*pProduct q+x.2*(pProduct q-aProduct q):=by
      simp only [pProduct,aProduct,List.map_cons,List.prod_cons]
      noncomm_ring
    have hb:‖pProduct (x::q)-aProduct (x::q)‖≤
        ‖x.1-x.2‖*‖pProduct q‖+‖x.2‖*‖pProduct q-aProduct q‖:=by
      rw [h]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    simp only [pCost,dCost,List.map_cons,List.sum_cons] at ih ⊢
    linarith [hb, ih, mul_add ‖x.1-x.2‖ ‖pProduct q‖ ((List.map (fun q=>‖pProduct q‖) l).sum),
      mul_add ‖x.2‖ ‖pProduct q-aProduct q‖ ((List.map (fun q=>‖pProduct q-aProduct q‖) l).sum)]

def extend (r:W (A:=A)) (l:List (W (A:=A))):List (W (A:=A)):=
  r.flatMap (fun x=>l.map (List.cons x))

theorem extend_P (r:W (A:=A)) (l:List (W (A:=A))):
    pCost (extend r l)≤rowP r*pCost l:=by
  induction r with
  | nil=>simp [extend,pCost,rowP]
  | cons x r ih=>
    have h:=prepend_P x l
    change pCost ((l.map (List.cons x))++extend r l)≤_
    simp only [pCost,rowP,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ih ⊢
    rw [add_mul]
    exact add_le_add h ih

theorem extend_D (r:W (A:=A)) (l:List (W (A:=A))):
    dCost (extend r l)≤rowD r*pCost l+rowA r*dCost l:=by
  induction r with
  | nil=>simp [extend,pCost,dCost,rowD,rowA]
  | cons x r ih=>
    have h:=prepend_D x l
    change dCost ((l.map (List.cons x))++extend r l)≤_
    simp only [pCost,dCost,rowD,rowA,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ih ⊢
    rw [add_mul,add_mul]
    linarith

def expand : List (W (A:=A))→List (W (A:=A))
 | []=>[[]]
 | r::l=>extend r (expand l)

def diffPrice (r ε:ℝ):ℕ→ℝ
 | 0=>0
 | n+1=>ε*r^n+r*diffPrice r ε n

theorem price_nonneg (r ε:ℝ) (hr:0≤r) (hε:0≤ε) (n:ℕ):0≤diffPrice r ε n:=by
  induction n with
  | zero=>simp [diffPrice]
  | succ n ih=>exact add_nonneg (mul_nonneg hε (pow_nonneg hr _)) (mul_nonneg hr ih)

theorem budget [NormOneClass A] (l:List (W (A:=A))) (r ε:ℝ) (hr:0≤r) (hε:0≤ε)
    (h:∀ x∈l,rowP x≤r ∧ rowA x≤r ∧ rowD x≤ε):
    pCost (expand l)≤r^l.length ∧ dCost (expand l)≤diffPrice r ε l.length:=by
  induction l with
  | nil=>simp [expand,pCost,dCost,diffPrice,pProduct,aProduct]
  | cons x l ih=>
    obtain ⟨hp,ha,hd⟩:=h x (by simp)
    obtain ⟨h1,h2⟩:=ih (fun y hy=>h y (by simp [hy]))
    have nn:=costs_nonneg (expand l)
    simp only [expand,List.length_cons,pow_succ,diffPrice]
    constructor
    · calc
        _≤rowP x*pCost (expand l):=extend_P _ _
        _≤r*pCost (expand l):=mul_le_mul_of_nonneg_right hp nn.1
        _≤r*r^l.length:=mul_le_mul_of_nonneg_left h1 hr
        _=_:=mul_comm _ _
    · calc
        _≤rowD x*pCost (expand l)+rowA x*dCost (expand l):=extend_D _ _
        _≤ε*pCost (expand l)+r*dCost (expand l):=add_le_add
          (mul_le_mul_of_nonneg_right hd nn.1) (mul_le_mul_of_nonneg_right ha nn.2)
        _≤_:=add_le_add (mul_le_mul_of_nonneg_left h1 hε) (mul_le_mul_of_nonneg_left h2 hr)

theorem exact_price (r ε:ℝ) (n:ℕ):
    diffPrice r ε (n+1)=(n+1:ℕ)*ε*r^n:=by
  induction n with
  | zero=>simp [diffPrice]
  | succ n ih=>
    rw [diffPrice,ih,pow_succ]
    push_cast
    ring

theorem valid_cost (l:List (W (A:=A))) (valid:W (A:=A)→Bool):
    dCost (l.filter valid)≤dCost l:=by
  induction l with
  | nil=>simp [dCost]
  | cons x l ih=>
    cases hv:valid x
    · simp [List.filter_cons,hv,dCost] at *
      exact ih.trans (by linarith [norm_nonneg (pProduct x-aProduct x)])
    · simp [List.filter_cons,hv,dCost] at *
      linarith

end XuGap.ActualStationaryDecoratedWordDifference948
end
#print axioms XuGap.ActualStationaryDecoratedWordDifference948.prepend_D
#print axioms XuGap.ActualStationaryDecoratedWordDifference948.extend_D
#print axioms XuGap.ActualStationaryDecoratedWordDifference948.budget
#print axioms XuGap.ActualStationaryDecoratedWordDifference948.exact_price
#print axioms XuGap.ActualStationaryDecoratedWordDifference948.valid_cost
