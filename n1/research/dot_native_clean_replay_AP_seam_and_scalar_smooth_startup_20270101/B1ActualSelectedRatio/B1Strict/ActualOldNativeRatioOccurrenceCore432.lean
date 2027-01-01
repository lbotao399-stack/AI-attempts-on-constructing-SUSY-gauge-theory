import ActualOldNativePhysicalWindowResidualUnified432
import Mathlib.Analysis.Complex.Exponential
/-! Import-only native split of literal original
OriginalActualSelectedWindowMean851 and ActualSelectedRatioOccurrence432,
with unchanged definition of actualFullMean, actualRatioChain,
RatioLabel/Endpoints/FullReads/Coefficient/Exponent. No arbitrary
covariance or marginal fit. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
def actualFullMean (A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ):G→ℝ:=
  -(actualRtilde A O 0)ᵀ *ᵥ j
end
end XuGap.ActualSelectedWindowMean851
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
def actualRatioChain (A E : Matrix G G ℝ) (i j : G) : List G → ℝ
  | []=>A i j
  | x::xs=>-(E i x)*actualRatioChain A E x j xs
inductive RatioLabel (G I : Type*) where
  | linear (i:I)
  | quadratic (i j:I) (first:G) (rest:List G)
def ratioEndpoints : RatioLabel G I → List I
  | .linear i=>[i]
  | .quadratic i j _ _=>[i,j]
def ratioFullReads (loc : I↪G) : RatioLabel G I → List G
  | .linear i=>[loc i]
  | .quadratic i j x l=>loc i::x::l++[loc j]
def ratioCoefficient (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) :
    RatioLabel G I → ℂ
  | .linear i=>-β*(g:ℂ)*((A *ᵥ actualFullMean A O source+source) (loc i):ℂ)
  | .quadratic i j x l=>
    β*(g:ℂ)^2/2*(actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc j) (x::l):ℂ)
def ratioExponent (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G)
    (z:I→ℝ) (q : RatioLabel G I) : ℂ :=
  ratioCoefficient A O source β g loc q *
    ((ratioEndpoints q).map fun i=>(z i:ℂ)).prod
def ratioPrice (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (q : RatioLabel G I) : ℝ :=
  Real.sqrt ‖ratioCoefficient A O source β g loc q‖
theorem actualOldNativeRatioMeanExact432(A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ)(i:G):
    actualFullMean A O j i= -(∑x:G,actualRtilde A O 0 x i*j x):=by
  simp [actualFullMean,Matrix.neg_mulVec,Matrix.mulVec,dotProduct]
theorem actualOldNativeRatioLinearExact432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i:I):
    ratioExponent A O j β g loc z (.linear i)=
      -β*(g:ℂ)*((A*ᵥactualFullMean A O j+j) (loc i):ℂ)*(z i:ℂ):=by
  simp [ratioExponent,ratioCoefficient,ratioEndpoints]
theorem actualOldNativeRatioQuadraticExact432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i k:I)(x:G)(l:List G):
    ratioExponent A O j β g loc z (.quadratic i k x l)=
      β*(g:ℂ)^2/2*(actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::l):ℂ)*(z i:ℂ)*(z k:ℂ):=by
  simp [ratioExponent,ratioCoefficient,ratioEndpoints,mul_assoc]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMeanExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioQuadraticExact432
