import MomentHaar
import Vacuum

/-! The same real-frame, empty-insertion Pfaffian appears in the
balanced contact formula and in the spectral coefficient theorem.
Polynomial extensionality identifies every coefficient on the closed
support of one sector. All estimates use the undivided Haar laws. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory Gauge1655
open scoped Matrix Polynomial
namespace Moment1655

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (es os : List (Tag N))
    (n : ℕ) (even : N.val = 2*n)

def spectralWeight (k : ℕ) (U : supportSet β b) : ℝ :=
  (Actual1655.Spectral.coeffAt e k U.val).re

include sym even

/-- The empty insertion is exactly the oriented Pfaffian. The cap needed
by the spectral theorem follows from membership in this closed support. -/
theorem spectral_poly (U : supportSet β b) :
    Contact1655.ordP (Contact1655.layout (N.val^4))
      (blockCharge false _ * flatD e U.val) (blockCharge false _) [] =
      Actual1655.Spectral.vacuumPoly e U.val := by
  apply Polynomial.funext
  intro m
  rw [Contact1655.ordP_eval _ _ _ (flatStartSkew β b sym e U.val U.property)
    (flatSkew _), Actual1655.Spectral.vacuum_eval e U.val
      (support_cap β b sym U.val U.property) n even]
  exact (flatInserted β b sym e U.val U.property m []).symm

theorem spectral_coeff (k : ℕ) (U : supportSet β b) :
    coeffAt β b e k U = Actual1655.Spectral.coeffAt e k U.val := by
  rw [coeffAt, spectral_poly β b sym e n even U]
  exact Actual1655.Spectral.vacuum_coeff e U.val k

theorem spectral_nonneg (k : ℕ) (U : supportSet β b) :
    0 ≤ spectralWeight β b e k U :=
  (Actual1655.Spectral.coeff_nonnegative e U.val
    (support_cap β b sym U.val U.property) n even k).2

theorem spectral_id (k : ℕ) (U : supportSet β b) :
    coeffAt β b e k U = (spectralWeight β b e k U : ℂ) := by
  rw [spectral_coeff β b sym e n even k U]
  apply Complex.ext
  · rfl
  · exact (Actual1655.Spectral.coeff_nonnegative e U.val
      (support_cap β b sym U.val U.property) n even k).1

/-- The actual Haar vacuum coefficient is a nonnegative real mass integral. -/
theorem spectral_vacuum (ha : 0 < a) (Z : ℂ[X])
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z) (k : ℕ) :
    let w := weightedCoeff β b (spectralWeight β b e k)
    Integrable w (supportMeasure β b) ∧
    Z.coeff k = ((∫ U, w U ∂supportMeasure β b) : ℝ) ∧
    ‖Z.coeff k‖ = ∫ U, w U ∂supportMeasure β b :=
  vac_integral a β b sym e ha Z vac k (spectralWeight β b e k)
    (spectral_nonneg β b sym e n even k) (spectral_id β b sym e n even k)

theorem spectral_majorant (ha : 0 < a) (bal : es.length = os.length)
    (P : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (k : ℕ) (q : supportSet β b → ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ q U)
    (hint : Integrable (fun U => q U * weightedCoeff β b (spectralWeight β b e k) U)
      (supportMeasure β b)) :
    ‖P.coeff k‖ ≤ ∫ U, q U * weightedCoeff β b (spectralWeight β b e k) U
      ∂supportMeasure β b :=
  coeff_majorant a β b sym e es os ha bal P law k (spectralWeight β b e k)
    (spectral_nonneg β b sym e n even k) (spectral_id β b sym e n even k) q hminor hint

/-- Every mass coefficient obeys the fixed-sector bound on an even torus. -/
theorem spectral_bound (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z) (k : ℕ) (B : ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ B) :
    ‖P.coeff k‖ ≤ B * ‖Z.coeff k‖ :=
  coeff_bound a β b sym e es os ha bal P Z law vac k (spectralWeight β b e k)
    (spectral_nonneg β b sym e n even k) (spectral_id β b sym e n even k) B hminor

theorem spectral_zero (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z) (k : ℕ)
    (hz : Z.coeff k = 0) : P.coeff k = 0 :=
  coeff_zero_of_vacuum a β b sym e es os ha bal P Z law vac k (spectralWeight β b e k)
    (spectral_nonneg β b sym e n even k) (spectral_id β b sym e n even k) hz

#print axioms spectral_poly
#print axioms spectral_coeff
#print axioms spectral_nonneg
#print axioms spectral_id
#print axioms spectral_vacuum
#print axioms spectral_majorant
#print axioms spectral_bound
#print axioms spectral_zero

end Moment1655
