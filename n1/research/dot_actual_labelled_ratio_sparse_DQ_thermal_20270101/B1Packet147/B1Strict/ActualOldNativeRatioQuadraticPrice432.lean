import ActualOldNativeRatioCompleteOrderedRoster432
import ActualOldNativeRatioPhysicalHalfChain432
/-! Literal physical prefactor y g²/2=1/2 (g=1/sqrt y). Thus
square-root price of an ordered quadratic ratio coefficient is
the product of genuine half-absolute matrix factors, including
every repeated intermediate coordinate and terminal Gram. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
def actualOldNativePositiveRatioChain432(A E:Matrix G G ℝ)(i j:G):List G→ℝ
  | []=>A i j
  | x::xs=>E i x*actualOldNativePositiveRatioChain432 A E x j xs
theorem actualOldNativePositiveRatioChainNonneg432(A E:Matrix G G ℝ)
    (hA:∀i j,0≤A i j)(hE:∀i j,0≤E i j)(i j:G)(l:List G):
    0≤actualOldNativePositiveRatioChain432 A E i j l:=by
  induction l generalizing i with
  | nil=>exact hA i j
  | cons x xs ih=>exact mul_nonneg (hE i x) (ih x)
theorem actualOldNativeRatioAbsSqrtChain432(A E:Matrix G G ℝ)(i j:G)(l:List G):
    Real.sqrt |actualRatioChain A E i j l|=
      actualOldNativePositiveRatioChain432 (fun a b=>Real.sqrt |A a b|) (fun a b=>Real.sqrt |E a b|) i j l:=by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    rw [actualRatioChain,actualOldNativePositiveRatioChain432,abs_mul,abs_neg,Real.sqrt_mul (abs_nonneg _),ih]
theorem actualOldNativeRatioWeightedHalfChainBound432(A E:Matrix G G ℝ)
    (d:G→G→ℝ)(η:ℝ)(hη:0≤η)(hd:∀i j,0≤d i j)(i j:G)(l:List G):
    Real.sqrt |actualRatioChain A E i j l|≤
      actualOldNativePositiveRatioChain432 (halfWeight d η A) (halfWeight d η E) i j l:=by
  have he(M:Matrix G G ℝ)(a b:G):Real.sqrt |M a b|≤halfWeight d η M a b:=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (mul_nonneg hη (hd a b)))
  induction l generalizing i with
  | nil=>exact he A i j
  | cons x xs ih=>
    rw [actualRatioChain,abs_mul,abs_neg,Real.sqrt_mul (abs_nonneg _),actualOldNativePositiveRatioChain432]
    exact mul_le_mul (he E i x) (ih x) (Real.sqrt_nonneg _) (halfWeight_nonneg d η E i x)
theorem actualOldNativeRatioQuadraticPriceExact432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(y:ℝ)(hy:0<y)(loc:I↪G)(i k:I)(x:G)(l:List G):
    ratioPrice A O j (y:ℂ) (Real.sqrt y)⁻¹ loc (.quadratic i k x l)=
      Real.sqrt (1/2:ℝ)*Real.sqrt |actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::l)|:=by
  have hs:Real.sqrt y≠0:=(Real.sqrt_pos.2 hy).ne'
  have hScale:y*((Real.sqrt y)⁻¹)^2=1:=by
    field_simp [hs]
    exact (Real.sq_sqrt hy.le).symm
  have hC:(y:ℂ)*(((Real.sqrt y)⁻¹:ℝ):ℂ)^2=1:=by exact_mod_cast hScale
  unfold ratioPrice ratioCoefficient
  rw [hC]
  rw [norm_mul,Complex.norm_div,norm_one,show ‖(2:ℂ)‖=2 by norm_num,
    Complex.norm_real,Real.norm_eq_abs,Real.sqrt_mul (by norm_num)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioAbsSqrtChain432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioWeightedHalfChainBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioQuadraticPriceExact432
