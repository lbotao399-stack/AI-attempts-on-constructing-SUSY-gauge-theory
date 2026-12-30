import MidpointComplexGram432
import NativeEndcaps432
import NativeHalfWordBinding432

/-! Exact unchanged initial/final native pair endcaps, with the new varying
midpoint heat kernel. Physical binding of the full paper's source to
these original action identities and actual common Haar geometry is
still an upstream supplier. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
set_option autoImplicit false
variable {Q : Type} [Fintype Q] [DecidableEq Q] {J : Type} [Fintype J] {Z : Type}

/-- Direct literal extension of original ComplexKernel.kernel_pair with
the same occupied initial vector and final site-pair insertion. -/
theorem midpoint_kernel_pair (r : State Q) (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (s : J → ℝ) (x y : Z) (A B : Carrier Q) (Y T : Super Q)
    (hy : ∀ X,Y X=A*X+X*Aᴴ) (hb : ∀ X,T X=B*X+X*Bᴴ) (u m : ℝ) :
    evaluateAt r (exponential (m • T) *
      exponential (u • quantize (twoSides r) (packedXY (H x) (H y) s (v x) (v y))) *
      exponential Y) =
    midpointComplex r H v u (fun _=>initialVector r A) (fun _=>exponential (m•B)) r s x y := by
  change ((exponential (m•T))
    ((exponential (u • quantize (twoSides r) (packedXY (H x) (H y) s (v x) (v y))))
      (exponential Y (projectorAt r)))) r r=_
  rw [initial_heat Y A r hy,paired_action T B hb m]
  rfl

/-- Finite actual unsigned native vacuum thermal matrix, no division by
any pointwise heat amplitude. Normalization and common Haar integration
are separate; the trace/horizon assumptions are explicitly those of the
original paired generator comparison. -/
theorem midpoint_thermal_psd {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (A B : Carrier Q) (Y T : Super Q)
    (hy : ∀ X,Y X=A*X+X*Aᴴ) (hb : ∀ X,T X=B*X+X*Bᴴ)
    (m : ℝ) {ι : Type} [Fintype ι] (x : ι→Z) :
    (Matrix.of (fun a b => evaluateAt r (exponential (m•T) *
      exponential (u • quantize (twoSides r) (packedXY (H (x a)) (H (x b)) (fun _=>1) (v (x a)) (v (x b)))) *
      exponential Y))).PosSemidef := by
  simp_rw [midpoint_kernel_pair r H v (fun _=>1) _ _ A B Y T hy hb u m]
  exact midpoint_complex_psd hu r H v ht hh _ _ r x

/-- Left ordered native endword as literal half-specific matrix on the
final mass endcap. The previous whole-upper-word theorem supplies the
graded opposite-word phase when its actual matrix grade is known; no
paper contact or spin-label identification is added by this receiver. -/
def endWord (B : Carrier Q) (m : ℝ) (w : List (Bool × Q)) : Carrier Q :=
  nativeLowerEnd w * exponential (m•B)

theorem midpoint_endword_psd {u : ℝ} (hu : 0≤u) (r : State Q)
    (H : Z → Mat Q) (v : Z → J → Q → ℂ)
    (ht : ∀ y,Matrix.trace (H y)=0) (hh : ∀ y,star (H y)=H y)
    (A B : Carrier Q) (m : ℝ) {ι : Type} [Fintype ι]
    (x : ι→Z) (w : ι→List (Bool × Q)) (g : ι→ℂ) :
    (Matrix.of (fun a b => midpointComplex r (H∘x) (v∘x) u
      (fun _=>initialVector r A) (fun j=>g j • endWord B m (w j)) r (fun _=>1) a b)).PosSemidef :=
  midpoint_complex_psd hu r (H∘x) (v∘x) (fun j=>ht (x j)) (fun j=>hh (x j)) _ _ r id

#print axioms midpoint_kernel_pair
#print axioms midpoint_thermal_psd
#print axioms midpoint_endword_psd
end TwistedVacuum
end
