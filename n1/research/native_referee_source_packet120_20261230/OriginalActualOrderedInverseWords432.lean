import OriginalActualPhysicalWindowJet432
import OriginalActualHeldInverseQuadraticScore432
import Mathlib.Tactic
/-! Ordered inverse differentiation, with every R factor the same true
local inverse at the same physical curve point. Each new mark either
strikes one A block or replaces one R by -R A_[a] R. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualOrderedInverseWords432
open OriginalActualHeldInverseQuadraticScore432
inductive Piece (M:Type*) where
| inverse
| precision (marks:List M)
abbrev Word (M:Type*) := List (Piece M)

variable {M:Type*} {G:Type} [Fintype G] [DecidableEq G]

def evalPiece (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ):Piece M→Matrix G G ℝ
  | .inverse=>Q
  | .precision l=>A l

def evalWord (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ):Word M→Matrix G G ℝ
  | []=>1
  | p::w=>evalPiece A Q p*evalWord A Q w

def strikePiece (a:M):Piece M→Bool×Word M
  | .inverse=>(false,[.inverse,.precision [a],.inverse])
  | .precision l=>(true,[.precision (a::l)])

def strikeWord (a:M):Word M→List (Bool×Word M)
  | []=>[]
  | p::w=>(let q:=strikePiece a p;(q.1,q.2++w))::
      (strikeWord a w).map fun q=>(q.1,p::q.2)

def signed (b:Bool)(X:Matrix G G ℝ):Matrix G G ℝ:=if b then X else -X

def wordSum (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(W:List (Bool×Word M)):Matrix G G ℝ:=
  (W.map fun q=>signed q.1 (evalWord A Q q.2)).sum

def signedStrike (a:M)(q:Bool×Word M):List (Bool×Word M):=
  (strikeWord a q.2).map fun p=>(q.1==p.1,p.2)

def inverseWords : List M→List (Bool×Word M)
  | []=>[(true,[.inverse])]
  | a::l=>(inverseWords l).flatMap (signedStrike a)

theorem evalWord_append (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(v w:Word M):
    evalWord A Q (v++w)=evalWord A Q v*evalWord A Q w:=by
  induction v with
  | nil=>simp [evalWord]
  | cons p v ih=>simp [evalWord,ih,Matrix.mul_assoc]

omit [DecidableEq G] in
theorem signed_mul (b:Bool)(X Y:Matrix G G ℝ):
    signed b (X*Y)=signed b X*Y:=by cases b <;> simp [signed]

omit [DecidableEq G] in
theorem mul_signed (b:Bool)(X Y:Matrix G G ℝ):
    signed b (X*Y)=X*signed b Y:=by cases b <;> simp [signed]

theorem wordSum_prepend (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(p:Piece M)
    (W:List (Bool×Word M)):
    wordSum A Q (W.map fun q=>(q.1,p::q.2))=evalPiece A Q p*wordSum A Q W:=by
  induction W with
  | nil=>simp [wordSum]
  | cons q W ih=>
    change signed q.1 (evalWord A Q (p::q.2))+wordSum A Q (W.map fun q=>(q.1,p::q.2))=
      evalPiece A Q p*(signed q.1 (evalWord A Q q.2)+wordSum A Q W)
    rw [ih,Matrix.mul_add]
    congr 1
    exact mul_signed q.1 _ _

theorem wordSum_strike (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(a:M)(p:Piece M)(w:Word M):
    wordSum A Q (strikeWord a (p::w))=
      signed (strikePiece a p).1 (evalWord A Q (strikePiece a p).2)*evalWord A Q w+
        evalPiece A Q p*wordSum A Q (strikeWord a w):=by
  change signed (strikePiece a p).1 (evalWord A Q ((strikePiece a p).2++w))+
    wordSum A Q ((strikeWord a w).map fun q=>(q.1,p::q.2))=_
  rw [evalWord_append,signed_mul,wordSum_prepend]

theorem evalPiece_curve (A:List M→ℝ→Matrix G G ℝ)(Q:ℝ→Matrix G G ℝ)
    (a:M)(s:ℝ)
    (ha:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s)
    (hq:∀x y,HasDerivAt (fun t=>Q t x y) (-(Q s*A [a] s*Q s) x y) s)
    (p:Piece M)(x y:G):
    HasDerivAt (fun t=>evalPiece (fun l=>A l t) (Q t) p x y)
      (signed (strikePiece a p).1 (evalWord (fun l=>A l s) (Q s) (strikePiece a p).2) x y) s:=by
  cases p with
  | inverse=>simpa [evalPiece,strikePiece,signed,evalWord,Matrix.mul_assoc] using hq x y
  | precision l=>simpa [evalPiece,strikePiece,signed,evalWord] using ha l x y

theorem evalWord_curve (A:List M→ℝ→Matrix G G ℝ)(Q:ℝ→Matrix G G ℝ)
    (a:M)(s:ℝ)
    (ha:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s)
    (hq:∀x y,HasDerivAt (fun t=>Q t x y) (-(Q s*A [a] s*Q s) x y) s)
    (w:Word M)(x y:G):
    HasDerivAt (fun t=>evalWord (fun l=>A l t) (Q t) w x y)
      (wordSum (fun l=>A l s) (Q s) (strikeWord a w) x y) s:=by
  induction w generalizing x y with
  | nil=>simpa [evalWord,strikeWord,wordSum] using hasDerivAt_const s ((1:Matrix G G ℝ) x y)
  | cons p w ih=>
    rw [wordSum_strike]
    exact matrix_mul_curve_entry (evalPiece_curve A Q a s ha hq p) ih x y

omit [Fintype G] [DecidableEq G] in
theorem signed_comp (b c:Bool)(X:Matrix G G ℝ):signed b (signed c X)=signed (b==c) X:=by
  cases b <;> cases c <;> simp [signed]

theorem wordSum_sign (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(b:Bool)(W:List (Bool×Word M)):
    wordSum A Q (W.map fun q=>(b==q.1,q.2))=signed b (wordSum A Q W):=by
  cases b <;> induction W with
  | nil=>simp [wordSum,signed]
  | cons q W ih=>
    change signed (_==q.1) (evalWord A Q q.2)+wordSum A Q (W.map fun q=>(_==q.1,q.2))=
      signed _ (signed q.1 (evalWord A Q q.2)+wordSum A Q W)
    rw [ih,←signed_comp]
    simp [signed,add_comm]

theorem wordSum_append (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)(W V:List (Bool×Word M)):
    wordSum A Q (W++V)=wordSum A Q W+wordSum A Q V:=by simp [wordSum]

theorem wordSum_curve (A:List M→ℝ→Matrix G G ℝ)(Q:ℝ→Matrix G G ℝ)
    (a:M)(s:ℝ)
    (ha:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s)
    (hq:∀x y,HasDerivAt (fun t=>Q t x y) (-(Q s*A [a] s*Q s) x y) s)
    (W:List (Bool×Word M))(x y:G):
    HasDerivAt (fun t=>wordSum (fun l=>A l t) (Q t) W x y)
      (wordSum (fun l=>A l s) (Q s) (W.flatMap (signedStrike a)) x y) s:=by
  induction W with
  | nil=>simpa [wordSum] using hasDerivAt_const s (0:ℝ)
  | cons p W ih=>
    rw [List.flatMap_cons,wordSum_append,signedStrike,wordSum_sign]
    have h:=evalWord_curve A Q a s ha hq p.2 x y
    have hs:HasDerivAt (fun t=>signed p.1 (evalWord (fun l=>A l t) (Q t) p.2) x y)
      (signed p.1 (wordSum (fun l=>A l s) (Q s) (strikeWord a p.2)) x y) s:=by
        cases p.1
        · change HasDerivAt (-(fun t=>evalWord (fun l=>A l t) (Q t) p.2 x y))
            (-wordSum (fun l=>A l s) (Q s) (strikeWord a p.2) x y) s
          exact h.neg
        · simpa [signed] using h
    exact hs.add ih

theorem actual_repeated_inverse_curve (A:List M→ℝ→Matrix G G ℝ)(Q:ℝ→Matrix G G ℝ)
    (a:M)(s:ℝ)(l:List M)
    (ha:∀l x y,HasDerivAt (fun t=>A l t x y) (A (a::l) s x y) s)
    (hq:∀x y,HasDerivAt (fun t=>Q t x y) (-(Q s*A [a] s*Q s) x y) s)(x y:G):
    HasDerivAt (fun t=>wordSum (fun l=>A l t) (Q t) (inverseWords l) x y)
      (wordSum (fun l=>A l s) (Q s) (inverseWords (a::l)) x y) s:=
  wordSum_curve A Q a s ha hq (inverseWords l) x y

end XuGap.OriginalActualOrderedInverseWords432
#print axioms XuGap.OriginalActualOrderedInverseWords432.evalWord_append
#print axioms XuGap.OriginalActualOrderedInverseWords432.wordSum_strike
#print axioms XuGap.OriginalActualOrderedInverseWords432.evalPiece_curve
#print axioms XuGap.OriginalActualOrderedInverseWords432.evalWord_curve
#print axioms XuGap.OriginalActualOrderedInverseWords432.wordSum_sign
#print axioms XuGap.OriginalActualOrderedInverseWords432.wordSum_curve
#print axioms XuGap.OriginalActualOrderedInverseWords432.actual_repeated_inverse_curve
