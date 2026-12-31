import OriginalActualRatioEndpointEnvelope851
import OriginalActualSelectedWindowMean851
import OriginalActualRatioHalfWeightChain851
import Mathlib.Tactic

/-! Original (10.25),(10.27): exact labelled linear and ordered
quadratic ratio terms on the SAME selected full affine mean/covariance.
Selected Gaussian coordinates are endpoint restrictions; coefficient
chains use the FULL original Gram/defect and retain internal labels.
No replacement by inverse of an arbitrary marginal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open XuGap.ActualRatioEndpointEnvelope851
open XuGap.ActualSelectedWindowMean851
open XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- One true ordered ratio path. k+1 E factors followed by the
actual full linear Gram A coefficient. Every intermediate index
is retained; both endpoints may be the same physical coordinate. -/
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

/-- Actual mean residual −β g (A aBar+j)_i, and same C precision
defect (I+E)^−1 A−A expanded in the ordered chain. β real scale
can be complex; g remains the fixed comparison real parameter. -/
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

theorem actualRatioEndpointCount (q : RatioLabel G I) : (ratioEndpoints q).length≤2 := by
  cases q <;> decide

theorem actualRatioExponent_bound
    (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G)
    (z:I→ℝ) (q : RatioLabel G I) :
    ‖ratioExponent A O source β g loc z q‖ ≤
      (ratioPrice A O source β g loc q)^2*
        (1+(((ratioEndpoints q).map fun i=>(z i)^2)).sum) := by
  have hs:=Real.sq_sqrt (norm_nonneg (ratioCoefficient A O source β g loc q))
  cases q with
  | linear i=>
    simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,ratioPrice,Real.sq_sqrt (norm_nonneg _),norm_mul,Complex.norm_real,
      Real.norm_eq_abs,List.sum_cons,List.sum_nil,add_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [sq_nonneg (|z i|-1/2),sq_abs (z i)]
  | quadratic i j x l=>
    simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,ratioPrice,Real.sq_sqrt (norm_nonneg _),norm_mul,Complex.norm_real,
      Real.norm_eq_abs,List.sum_cons,List.sum_nil,add_zero]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]

/-- This is literally the F0 ratio envelope of the integrated
generated owner receiver, with x=sqrt abs coefficient and endpoint
counting list. For repeated i=j both occurrences are retained. -/
theorem actualRatioEnvelope_pointwise
    (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G)
    (q : RatioLabel G I) (hsmall:ratioPrice A O source β g loc q≤1)
    (z:I→ℝ) :
    ‖Complex.exp (ratioExponent A O source β g loc z q)-1‖≤
      actualRatioEnvelope (ratioEndpoints q) (ratioPrice A O source β g loc q) z :=
  actualPhysicalRatioPointwise (ratioEndpoints q) (ratioPrice A O source β g loc q)
    (fun z=>ratioExponent A O source β g loc z q) (Real.sqrt_nonneg _) hsmall
    (fun z=>actualRatioExponent_bound A O source β g loc z q) z

/-- Exact finite matrix Neumann truncation of the true ratio
precision defect; full inverse only in the final error identity.
At convergence ε<1 the remainder tends to zero. -/
theorem actualRatioFiniteIdentity (A E : Matrix G G ℝ) (k : ℕ) :
    (1+E)*(∑r∈Finset.range (k+1),(-E)^r*A) =
      A-(-E)^(k+1)*A := by
  induction k with
  | zero=>simp [Matrix.add_mul,Matrix.one_mul]
  | succ k ih=>
    rw [Finset.sum_range_succ,Matrix.mul_add,ih]
    rw [Matrix.add_mul,Matrix.one_mul,←Matrix.mul_assoc]
    have h:E*(-E)^(k+1)= -(-E)^(k+2):=by
      rw [pow_succ',Matrix.neg_mul,neg_neg]
    rw [h,Matrix.neg_mul]
    abel

#print axioms actualRatioEndpointCount
#print axioms actualRatioExponent_bound
#print axioms actualRatioEnvelope_pointwise
#print axioms actualRatioFiniteIdentity
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
open scoped BigOperators
variable {G I Γ : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype Γ]

/-- Literal selected ordered ratio labels, injected into full chain
roster so a selected label is used at most once. The endpoint
coordinate weight counts both occurrences when they coincide. -/
def selectedRatioRho (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I) (i:I):ℝ :=
  ∑γ,endpointMult (ratioEndpoints (lab γ)) i*ratioPrice A O source β g loc (lab γ)

theorem selectedRatioRho_bound (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I)
    (H:ℝ)(hit:∀i,(∑γ,if i∈ratioEndpoints (lab γ) then ratioPrice A O source β g loc (lab γ) else 0)≤H)
    (i:I) :
    16*selectedRatioRho A O source β g loc lab i≤32*H:=by
  simpa [selectedRatioRho] using actualEndpointColumnSmall
    (fun γ=>ratioEndpoints (lab γ)) (fun γ=>ratioPrice A O source β g loc (lab γ)) 2 H
    (fun _=>Real.sqrt_nonneg _) (fun γ=>actualRatioEndpointCount (lab γ)) hit i

theorem selectedRatioCoordinateSmall (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I)
    (H Kc:ℝ)(hReserve:32*H≤1/(2*Kc))
    (hit:∀i,(∑γ,if i∈ratioEndpoints (lab γ) then ratioPrice A O source β g loc (lab γ) else 0)≤H)
    (i:I) : 16*selectedRatioRho A O source β g loc lab i≤1/(2*Kc):=
  (selectedRatioRho_bound A O source β g loc lab H hit i).trans hReserve

theorem selectedRatioEndpointMass (q:RatioLabel G I) :
    (∑ i:I,endpointMult (ratioEndpoints q) i)≤2 :=by
  rw [actualEndpointMass]
  exact_mod_cast actualRatioEndpointCount q

/-- Once actual full ordered coefficient hit bound and small price
are supplied by the original half-chain source, these are exactly
the concrete F0/d/x values consumed by full selected integration. -/
def selectedRatioMayer (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I) (γ:Γ) (z:I→ℝ):ℂ :=
  Complex.exp (ratioExponent A O source β g loc z (lab γ))-1

def selectedRatioF0 (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I) (γ:Γ) (z:I→ℝ):ℝ :=
  actualRatioEnvelope (ratioEndpoints (lab γ)) (ratioPrice A O source β g loc (lab γ)) z

theorem selectedRatioF0_bound (A : Matrix G G ℝ) (O : NativeWindowRoster G)
    (source : G→ℝ) (β : ℂ) (g : ℝ) (loc:I↪G) (lab:Γ↪RatioLabel G I)
    (small:∀γ,ratioPrice A O source β g loc (lab γ)≤1) (γ:Γ) (z:I→ℝ):
    ‖selectedRatioMayer A O source β g loc lab γ z‖≤
      selectedRatioF0 A O source β g loc lab γ z :=
  actualRatioEnvelope_pointwise A O source β g loc (lab γ) (small γ) z

#print axioms selectedRatioRho_bound
#print axioms selectedRatioCoordinateSmall
#print axioms selectedRatioEndpointMass
#print axioms selectedRatioF0_bound
end Step17Source.Occupied.Marked
