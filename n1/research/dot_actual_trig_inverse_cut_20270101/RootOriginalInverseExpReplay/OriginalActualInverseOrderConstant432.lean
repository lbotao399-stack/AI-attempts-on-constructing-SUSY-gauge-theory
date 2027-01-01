import OriginalActualInverseMixedExpBudget432
import Mathlib.Tactic
/-! The actual absolute word count/price depends only on derivative
order, not on physical labels, volume, period, or history. Collapse
labels only for this deterministic numeric constant AFTER actual words
were generated; the physical kernels and marks are never erased. -/
noncomputable section
namespace XuGap.OriginalActualInverseOrderConstant432
open OriginalActualOrderedInverseWords432 OriginalActualOrderedInverseCounts432
 OriginalActualInverseWordWeighted432
variable {M:Type*}
def erasePiece : Piece M→Piece Unit
  | .inverse=>.inverse
  | .precision l=>.precision (l.map fun _=>())
def eraseWord (w:Word M):Word Unit:=w.map erasePiece
def eraseSigned (p:Bool×Word M):Bool×Word Unit:=(p.1,eraseWord p.2)

theorem erase_markCount (w:Word M):markCount (eraseWord w)=markCount w:=by
  induction w with
  | nil=>rfl
  | cons p w ih=>
    cases p with
    | inverse=>exact ih
    | precision l=>
      change (l.map fun _=>()).length+markCount (eraseWord w)=l.length+markCount w
      rw [List.length_map,ih]

theorem erase_strikeWord (a:M)(w:Word M):
    (strikeWord a w).map eraseSigned=strikeWord () (eraseWord w):=by
  induction w with
  | nil=>rfl
  | cons p w ih=>
    cases p with
    | inverse=>
      simp only [strikeWord,strikePiece,eraseWord,erasePiece,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,eraseSigned,List.map_map,Function.comp_def]
      congr 1
      change List.map (fun q => (q.1,Piece.inverse::eraseWord q.2)) (strikeWord a w)=
        List.map (fun q => (q.1,Piece.inverse::q.2)) (strikeWord () (eraseWord w))
      rw [←ih,List.map_map]
      rfl
    | precision l=>
      simp only [strikeWord,strikePiece,eraseWord,erasePiece,List.map_cons,List.nil_append,
        List.cons_append,eraseSigned,List.map_map,Function.comp_def]
      congr 1
      change List.map (fun q => (q.1,Piece.precision (l.map fun _=>())::eraseWord q.2)) (strikeWord a w)=
        List.map (fun q => (q.1,Piece.precision (l.map fun _=>())::q.2)) (strikeWord () (eraseWord w))
      rw [←ih,List.map_map]
      rfl

theorem erase_signedStrike (a:M)(p:Bool×Word M):
    (signedStrike a p).map eraseSigned=signedStrike () (eraseSigned p):=by
  unfold signedStrike
  simp only [List.map_map,Function.comp_def,eraseSigned]
  rw [←erase_strikeWord a p.2,List.map_map]
  rfl

theorem erase_inverseWords (l:List M):
    (inverseWords l).map eraseSigned=inverseWords (l.map fun _=>()):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [inverseWords,List.map_cons,List.map_flatMap]
    rw [←ih]
    simp only [List.flatMap_map]
    congr 1
    funext p
    exact erase_signedStrike a p

theorem erase_chainPrice (B K t T S:ℝ)(w:Word M):
    chainPrice B K t T S (eraseWord w)=chainPrice B K t T S w:=by
  induction w with
  | nil=>rfl
  | cons p w ih=>
    cases p <;> simp only [eraseWord,List.map_cons,erasePiece,chainPrice,piecePrice]
    all_goals rw [show List.map erasePiece w=eraseWord w from rfl,ih,erase_markCount]

theorem erase_list_unit (l:List M):(l.map fun _=>())=List.replicate l.length ():=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih,List.replicate_succ]

def fixedOrderConstant (B K T S:ℝ)(k:ℕ):ℝ:=
  ((inverseWords (List.replicate k ())).map fun p=>chainPrice B K 1 T S p.2).sum

theorem actual_inverse_constant_order_only (B K T S:ℝ)(l:List M):
    ((inverseWords l).map fun p=>chainPrice B K 1 T S p.2).sum=
      fixedOrderConstant B K T S l.length:=by
  unfold fixedOrderConstant
  rw [←erase_list_unit l,←erase_inverseWords l,List.map_map]
  simp only [Function.comp_def,eraseSigned,erase_chainPrice]

end XuGap.OriginalActualInverseOrderConstant432
#print axioms XuGap.OriginalActualInverseOrderConstant432.erase_markCount
#print axioms XuGap.OriginalActualInverseOrderConstant432.erase_strikeWord
#print axioms XuGap.OriginalActualInverseOrderConstant432.erase_signedStrike
#print axioms XuGap.OriginalActualInverseOrderConstant432.erase_inverseWords
#print axioms XuGap.OriginalActualInverseOrderConstant432.erase_chainPrice
#print axioms XuGap.OriginalActualInverseOrderConstant432.actual_inverse_constant_order_only
