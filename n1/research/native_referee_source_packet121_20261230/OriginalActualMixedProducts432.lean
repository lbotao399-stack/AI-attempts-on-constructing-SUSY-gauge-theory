import OriginalActualMixedPhysicalRowsBudget432
import Mathlib.Tactic
/-! Literal ordered split product for actual Gram, window, source and
rare mean residual. Each derivative occurrence is allocated once. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedProducts432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
variable {M:Type*}{G:Type}[Fintype G][DecidableEq G]

def mixedMatProd (A B:List M→Matrix G G ℝ)(l:List M):Matrix G G ℝ:=
  fun i j=>splitSum (fun p q=>(A p*B q) i j) (splitMarks l)

def mixedMatVec (A:List M→Matrix G G ℝ)(v:List M→G→ℝ)(l:List M):G→ℝ:=
  fun i=>splitSum (fun p q=>(A p*ᵥv q) i) (splitMarks l)

omit [DecidableEq G] in
theorem mixedMatProd_empty (A B:List M→Matrix G G ℝ):mixedMatProd A B []=A []*B []:=by
  ext i j
  simp [mixedMatProd,splitSum,splitMarks]

omit [DecidableEq G] in
theorem mixedMatVec_empty (A:List M→Matrix G G ℝ)(v:List M→G→ℝ):mixedMatVec A v []=A []*ᵥv []:=by
  funext i
  simp [mixedMatVec,splitSum,splitMarks]

omit [DecidableEq G] in
theorem mixedMatProd_curve (A B:List M→ℝ→Matrix G G ℝ)(a:M)(s:ℝ)(l:List M)
    (hA:∀p i j,HasDerivAt (fun t=>A p t i j) (A (a::p) s i j) s)
    (hB:∀p i j,HasDerivAt (fun t=>B p t i j) (B (a::p) s i j) s)(i j:G):
    HasDerivAt (fun t=>mixedMatProd (fun p=>A p t) (fun p=>B p t) l i j)
      (mixedMatProd (fun p=>A p s) (fun p=>B p s) (a::l) i j) s:=by
  unfold mixedMatProd
  simp only [Matrix.mul_apply,←sum_splitSum,splitMarks,splitSum_cons_mark]
  have he:splitSum (fun u v=>(∑ k:G,A (a::u) s i k*B v s k j)+(∑ k:G,A u s i k*B (a::v) s k j)) (splitMarks l)=
      ∑ k:G,splitSum (fun u v=>A (a::u) s i k*B v s k j+A u s i k*B (a::v) s k j) (splitMarks l):=by
    rw [sum_splitSum]
    unfold splitSum
    congr 1
    apply List.map_congr_left
    intro p _
    exact (Finset.sum_add_distrib).symm
  rw [he]
  apply HasDerivAt.fun_sum
  intro k _
  exact splitSum_curve (fun p t=>A p t i k) (fun p t=>B p t k j) a s
    (splitMarks l) (fun p _=>hA p.1 i k) (fun p _=>hB p.2 k j)

omit [DecidableEq G] in
theorem mixedMatVec_curve (A:List M→ℝ→Matrix G G ℝ)(v:List M→ℝ→G→ℝ)(a:M)(s:ℝ)(l:List M)
    (hA:∀p i j,HasDerivAt (fun t=>A p t i j) (A (a::p) s i j) s)
    (hv:∀p i,HasDerivAt (fun t=>v p t i) (v (a::p) s i) s)(i:G):
    HasDerivAt (fun t=>mixedMatVec (fun p=>A p t) (fun p=>v p t) l i)
      (mixedMatVec (fun p=>A p s) (fun p=>v p s) (a::l) i) s:=by
  unfold mixedMatVec
  simp only [Matrix.mulVec,dotProduct,←sum_splitSum,splitMarks,splitSum_cons_mark]
  have he:splitSum (fun p q=>(∑ k:G,A (a::p) s i k*v q s k)+(∑ k:G,A p s i k*v (a::q) s k)) (splitMarks l)=
      ∑ k:G,splitSum (fun p q=>A (a::p) s i k*v q s k+A p s i k*v (a::q) s k) (splitMarks l):=by
    rw [sum_splitSum]
    unfold splitSum
    congr 1
    apply List.map_congr_left
    intro p _
    exact (Finset.sum_add_distrib).symm
  rw [he]
  apply HasDerivAt.fun_sum
  intro k _
  exact splitSum_curve (fun p t=>A p t i k) (fun p t=>v p t k) a s
    (splitMarks l) (fun p _=>hA p.1 i k) (fun p _=>hv p.2 k)

end XuGap.OriginalActualMixedProducts432
#print axioms XuGap.OriginalActualMixedProducts432.mixedMatProd_empty
#print axioms XuGap.OriginalActualMixedProducts432.mixedMatVec_empty
#print axioms XuGap.OriginalActualMixedProducts432.mixedMatProd_curve
#print axioms XuGap.OriginalActualMixedProducts432.mixedMatVec_curve
