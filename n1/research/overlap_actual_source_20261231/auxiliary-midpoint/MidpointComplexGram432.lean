import MidpointFlow432
import NativeAdjoint432
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-! Arbitrary complex finite half-endcap Gram, using the actual native
unsigned Flow inequality on an indexed lifted argument space. Repeated
arguments can carry different L endcaps; no required identity of half
profiles, no projection to only real test coefficients. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {Q : Type} [Fintype Q] [DecidableEq Q] {J : Type} [Fintype J] {Z : Type}

/-- Hermiticity for real channel signs is inherited from the literal signed
Flow flip. Positivity below uses unsigned signs only. -/
theorem midpoint_complex_swap {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (U L : Z → Carrier Q) (i : State Q) (s : J → ℝ) (x y : Z) :
    star (midpointComplex r H v u U L i s x y)=midpointComplex r H v u U L i s y x := by
  unfold midpointComplex
  rw [scatterHeatXY hu r H v s x y (ht y) (hh y),scatterHeatXY hu r H v s y x (ht x) (hh x)]
  let W := exponential (signed (localDrift H u) (scatterXY v u) (doubledSign s) x y)
    (U x*(U y)ᴴ)
  change (both (L x) (L y) W)ᴴ i i=_
  rw [both_flip]
  dsimp [W]
  rw [star_exp _ _ (signed_flip (localDrift H u) (scatterXY v u) (doubledSign s) x y),
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem both_complex_scale (c d : ℂ) (P R X : Carrier Q) :
    both (c•P) (d•R) X = (c*star d) • both P R X := by
  simp only [both_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (star d) c]

/-- Lift the argument to the actual finite list indices so complex
coefficients can scale each final half-endcap independently, even when
the underlying gauge half field repeats. This realizes exactly the
conj(c_i)c_j quadratic form, not c_i c_j or its complex conjugate. -/
theorem midpoint_complex_quadratic {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (U L : Z → Carrier Q) (i : State Q) {ι : Type} [Fintype ι] (x : ι → Z) (c : ι → ℂ) :
    0≤(∑ a,∑ b,star (c a)*midpointComplex r H v u U L i (fun _=>1) (x a) (x b)*c b).re := by
  let H' : ι → Mat Q := H ∘ x
  let v' : ι → J → Q → ℂ := v ∘ x
  let U' : ι → Carrier Q := U ∘ x
  let L' : ι → Carrier Q := fun j => star (c j) • L (x j)
  have hp := midpoint_positive_flow hu r H' v' (fun j=>ht (x j)) (fun j=>hh (x j)) U' L' i
  have h := hp.pos (id : ι→ι) (fun _=>1)
  unfold form at h
  simp only [id_eq,mul_one,one_mul] at h
  have he (a b : ι) : midpointComplex r H' v' u U' L' i (fun _=>1) a b =
      star (c a)*midpointComplex r H v u U L i (fun _=>1) (x a) (x b)*c b := by
    unfold midpointComplex H' v' U' L'
    simp only [Function.comp_apply,both_complex_scale,star_star,Matrix.smul_apply,smul_eq_mul]
    ring
  simpa only [he,Complex.re_sum] using h

/-- Actual complex positive-semidefinite matrix, not merely positivity on
real scalar test coefficients. -/
theorem midpoint_complex_psd {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (U L : Z → Carrier Q) (i : State Q) {ι : Type} [Fintype ι] (x : ι → Z) :
    (Matrix.of (fun a b => midpointComplex r H v u U L i (fun _=>1) (x a) (x b))).PosSemidef := by
  let K := midpointComplex r H v u U L i (fun _=>1)
  have hswap (a b : Z) : star (K a b)=K b a :=
    midpoint_complex_swap hu r H v ht hh U L i _ a b
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact hswap (x b) (x a)
  · intro c
    change 0≤dotProduct (star c) ((Matrix.of (fun a b => K (x a) (x b))) *ᵥ c)
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Matrix.of_apply,Finset.mul_sum,← mul_assoc]
    have hq := midpoint_complex_quadratic hu r H v ht hh U L i x c
    have hreal : star (∑ a,∑ b,star (c a)*K (x a) (x b)*c b) =
        ∑ a,∑ b,star (c a)*K (x a) (x b)*c b := by
      simp only [star_sum,star_mul,star_star,hswap]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
    rw [Complex.nonneg_iff]
    exact ⟨hq,((Complex.conj_eq_iff_im).mp hreal).symm⟩

#print axioms midpoint_complex_swap
#print axioms both_complex_scale
#print axioms midpoint_complex_quadratic
#print axioms midpoint_complex_psd
end TwistedVacuum
end
