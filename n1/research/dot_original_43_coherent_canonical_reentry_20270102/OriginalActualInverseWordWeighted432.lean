import OriginalActualOrderedInverseCounts432
import OriginalActualSelectedMixedInverse432
import Mathlib.Tactic
/-! One literal word in the original mixed selected inverse (10.21).
Each preceding edge carries only the bounded total number of held
directions; the common exponential spare pays the shell convolution. -/
noncomputable section
namespace XuGap.OriginalActualInverseWordWeighted432
open Matrix
open scoped BigOperators
open OriginalActualOrderedInverseWords432 OriginalActualOrderedInverseCounts432
variable {M:Type*} {G:Type} [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem actual_root_matrix_product (A B:Matrix G G ℝ)(d:G→G→ℝ)(τ:G→ℝ)
    (ρ C K T S:ℝ)(m n k:ℕ)(hn:n≤k)
    (hρ:0≤ρ)(hC:0≤C)(hK:0≤K)(hT:0≤T)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hA:∀x y,|A x y|≤C*τ x^m*Real.exp (-((k:ℝ)+2)*ρ*d x y))
    (hB:∀x y,|B x y|≤K*τ x^n*Real.exp (-ρ*d x y))
    (hShell:∀x,∑ y:G,Real.exp (-ρ*d x y)≤S)(x z:G):
    |(A*B) x z|≤(C*K*T^n*S)*τ x^(m+n)*Real.exp (-ρ*d x z):=by
  have htx:=hτ x
  let D:=C*K*T^n*τ x^(m+n)*Real.exp (-ρ*d x z)
  have hD:0≤D:=by dsimp [D];positivity
  have hter (y:G):|A x y*B y z|≤D*Real.exp (-ρ*d x y):=by
    have hty:=hτ y
    have hp:τ y^n≤τ x^n*T^n*Real.exp ((n:ℝ)*ρ*d x y):=by
      have h:=pow_le_pow_left₀ hty (hmove x y) n
      rw [mul_pow,mul_pow,←Real.exp_nat_mul] at h
      exact h.trans_eq (by congr 1; ring)
    have he:Real.exp (-((k:ℝ)+2)*ρ*d x y)*Real.exp (-ρ*d y z)*Real.exp ((n:ℝ)*ρ*d x y)≤
      Real.exp (-ρ*d x z)*Real.exp (-ρ*d x y):=by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hnk:(n:ℝ)≤k:=by exact_mod_cast hn
      have hp':0≤((k:ℝ)-n)*ρ*d x y:=mul_nonneg (mul_nonneg (sub_nonneg.mpr hnk) hρ) (hd x y)
      nlinarith [mul_le_mul_of_nonneg_left (htri x y z) hρ]
    rw [abs_mul]
    calc
      _≤(C*τ x^m*Real.exp (-((k:ℝ)+2)*ρ*d x y))*(K*τ y^n*Real.exp (-ρ*d y z)):=
        mul_le_mul (hA x y) (hB y z) (abs_nonneg _) (by positivity)
      _≤(C*τ x^m*Real.exp (-((k:ℝ)+2)*ρ*d x y))*(K*(τ x^n*T^n*Real.exp ((n:ℝ)*ρ*d x y))*Real.exp (-ρ*d y z)):=by
        gcongr
      _=C*K*T^n*τ x^(m+n)*(Real.exp (-((k:ℝ)+2)*ρ*d x y)*Real.exp (-ρ*d y z)*Real.exp ((n:ℝ)*ρ*d x y)):=by rw [pow_add];ring
      _≤_:= (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by dsimp [D];ring)
  rw [Matrix.mul_apply]
  calc
    _≤∑y:G,|A x y*B y z|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑y:G,D*Real.exp (-ρ*d x y):=Finset.sum_le_sum fun y _=>hter y
    _≤D*S:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hShell x) hD
    _=_:=by dsimp [D];ring

def pieceDegree : Piece M→ℕ
  | .inverse=>0
  | .precision l=>l.length

def piecePrice (B K t:ℝ):Piece M→ℝ
  | .inverse=>B
  | .precision _=>K*t

def chainPrice (B K t T S:ℝ):Word M→ℝ
  | []=>1
  | p::w=>piecePrice B K t p*chainPrice B K t T S w*T^(markCount w)*S

omit [Fintype G] [DecidableEq G] in
theorem chainPrice_nonneg (B K t T S:ℝ)
    (hB:0≤B)(hK:0≤K)(ht:0≤t)(hT:0≤T)(hS:0≤S)(w:Word M):
    0≤chainPrice B K t T S w:=by
  induction w with
  | nil=>simp [chainPrice]
  | cons p w ih=>cases p <;> simp only [chainPrice,piecePrice] <;> positivity

theorem actual_inverse_word_entry_budget (A:List M→Matrix G G ℝ)(Q:Matrix G G ℝ)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ B K t T S:ℝ)(k:ℕ)
    (hρ:0≤ρ)(hB:0≤B)(hK:0≤K)(ht:0≤t)(hT:0≤T)(hS:0≤S)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)(hdiag:∀x,d x x=0)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (htri:∀x y z,d x z≤d x y+d y z)
    (hA:∀l, l≠[]→l.length≤k→∀x y,|A l x y|≤K*t*τ x^l.length*Real.exp (-((k:ℝ)+2)*ρ*d x y))
    (hQ:∀x y,|Q x y|≤B*Real.exp (-((k:ℝ)+2)*ρ*d x y))
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S)
    (w:Word M)(hw:goodWord w)(hdeg:markCount w≤k)(x y:G):
    |evalWord A Q w x y|≤chainPrice B K t T S w*τ x^(markCount w)*Real.exp (-ρ*d x y):=by
  induction w generalizing x y with
  | nil=>
    by_cases h:x=y
    · subst y
      simp [evalWord,chainPrice,markCount,hdiag]
    · simp [evalWord,chainPrice,markCount,h,Real.exp_nonneg]
  | cons p w ih=>
    have hp:markCount w≤k:=by cases p <;> simp [markCount] at hdeg <;> omega
    have hg:goodWord w:=by cases p <;> simp [goodWord] at hw <;> tauto
    have hV:∀x y,|evalPiece A Q p x y|≤piecePrice B K t p*τ x^(pieceDegree p)*Real.exp (-((k:ℝ)+2)*ρ*d x y):=by
      cases p with
      | inverse=>simpa [evalPiece,piecePrice,pieceDegree] using hQ
      | precision l=>exact hA l hw.1 (by have h:=hdeg; simp only [markCount] at h; omega)
    have hP:0≤piecePrice B K t p:=by cases p <;> simp [piecePrice] <;> positivity
    have hh:=actual_root_matrix_product (evalPiece A Q p) (evalWord A Q w) d τ ρ
      (piecePrice B K t p) (chainPrice B K t T S w) T S (pieceDegree p) (markCount w) k hp
      hρ hP (chainPrice_nonneg B K t T S hB hK ht hT hS w) hT hτ hd hmove htri hV (ih hg hp) hShell x y
    simpa only [evalWord,chainPrice,show markCount (p::w)=pieceDegree p+markCount w by cases p <;> simp [markCount,pieceDegree]] using hh

end XuGap.OriginalActualInverseWordWeighted432
#print axioms XuGap.OriginalActualInverseWordWeighted432.actual_root_matrix_product
#print axioms XuGap.OriginalActualInverseWordWeighted432.chainPrice_nonneg
#print axioms XuGap.OriginalActualInverseWordWeighted432.actual_inverse_word_entry_budget
