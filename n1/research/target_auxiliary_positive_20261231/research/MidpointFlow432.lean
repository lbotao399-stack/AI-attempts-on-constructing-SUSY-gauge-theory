import MidpointCrossing432
import NativeFlow432

/-! Actual separate-half native generator and unmodified exponential/Flow
receiver. The new crossing geometry supplies v(x) and v(y) on the same
channel set J; no common identical v premise. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {Q : Type} [Fintype Q] [DecidableEq Q] {J : Type} [Fintype J] {Z : Type}

def localDrift (H : Z → Mat Q) (u : ℝ) (x : Z) : Carrier Q := u • many (H x)

def scatterXY (v : Z → J → Q → ℂ) (u : ℝ) (l : Bool × J) (x : Z) : Carrier Q :=
  Real.sqrt u • emit l.1 (v x l.2)

def doubledSign (s : J → ℝ) (l : Bool × J) := s l.2

theorem scatterSumXY {u : ℝ} (hu : 0≤u) (v : Z → J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (X : Carrier Q) :
    (∑ l,doubledSign s l • both (scatterXY v u l x) (scatterXY v u l y) X) =
    u • ((∑ j,s j • both (emit true (v x j)) (emit true (v y j)) X)+
      ∑ j,s j • both (emit false (v x j)) (emit false (v y j)) X) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,scatterXY,doubledSign,both_scale,
    Real.mul_self_sqrt hu,smul_apply,smul_add,Finset.smul_sum]
  simp only [smul_comm _ u]

/-- Exact physical pair generator on the same source-derived twoSides
representation, including the reversed removal cross-Gram and unchanged
trace cancellation of the particle-hole side. -/
theorem scatterEqXY {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (ht : Matrix.trace (H y)=0) (hh : star (H y)=H y) (X : Carrier Q) :
    (u • quantize (twoSides r) (packedXY (H x) (H y) s (v x) (v y))) X =
      signed (localDrift H u) (scatterXY v u) (doubledSign s) x y X := by
  simp only [signed,add_apply,smul_apply,sum_apply]
  rw [decomposeXY r _ _ _ _ _ ht,scatterSumXY hu]
  simp only [localDrift,both_apply,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    star_trivial,many_star (H y) hh,smul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm]

/-- Whole exponential equality, not a first-order approximation. -/
theorem scatterHeatXY {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ) (s : J → ℝ) (x y : Z)
    (ht : Matrix.trace (H y)=0) (hh : star (H y)=H y) (X : Carrier Q) :
    exponential (u • quantize (twoSides r) (packedXY (H x) (H y) s (v x) (v y))) X =
      exponential (signed (localDrift H u) (scatterXY v u) (doubledSign s) x y) X :=
  compare_exp _ _ (scatterEqXY hu r H v s x y ht hh) X

theorem signed_one_eq {I : Type} [Fintype I] [DecidableEq I]
    (A : Z → Mat I) (D : J → Z → Mat I) (x y : Z) :
    signed A D (fun _=>1) x y=generator A D x y := by
  simp [signed,generator]

/-- Literal heat pair kernel: U and L are arbitrary half-endcap functions.
For unsigned AP channels the original Flow.positive_flow now applies to
the exact varying-midpoint operator action on the same carrier. -/
def midpointComplex (r : State Q) (H : Z → Mat Q) (v : Z → J → Q → ℂ) (u : ℝ)
    (U L : Z → Carrier Q) (i : State Q) (s : J → ℝ) (x y : Z) : ℂ :=
  both (L x) (L y)
    (exponential (u • quantize (twoSides r) (packedXY (H x) (H y) s (v x) (v y)))
      (U x*(U y)ᴴ)) i i

theorem midpoint_positive_flow {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (U L : Z → Carrier Q) (i : State Q) :
    Tested (fun x y => (midpointComplex r H v u U L i (fun _=>1) x y).re) := by
  have he : (fun x y => (midpointComplex r H v u U L i (fun _=>1) x y).re) =
      amplitude (localDrift H u) (scatterXY v u) U L i := by
    funext x y
    unfold midpointComplex
    rw [scatterHeatXY hu r H v _ x y (ht y) (hh y)]
    change (both (L x) (L y)
      (exponential (signed (localDrift H u) (scatterXY v u) (fun _=>1) x y)
        (U x*(U y)ᴴ)) i i).re=_
    rw [signed_one_eq]
    rfl
  rw [he]
  exact positive_flow _ _ U L i

#print axioms scatterSumXY
#print axioms scatterEqXY
#print axioms scatterHeatXY
#print axioms midpoint_positive_flow
end TwistedVacuum
end
