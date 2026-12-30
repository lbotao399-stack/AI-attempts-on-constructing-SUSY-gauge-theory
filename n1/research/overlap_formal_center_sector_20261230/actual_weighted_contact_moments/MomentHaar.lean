import GaugeSum

/-! Undivided, fixed-sector moments of balanced insertions.  The assumption
identifying a chosen vacuum coefficient with a nonnegative real function
is explicit.  The support measure is the pullback of product Haar and
the original corrected gauge density stays inside every integral. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory Gauge1655
open scoped Matrix Polynomial
namespace Moment1655

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (es os : List (Tag N))

abbrev supportMeasure : Measure (supportSet β b) :=
  (linkHaar N).comap (Subtype.val : supportSet β b → Bkg N)

def coeffAt (k : ℕ) (U : supportSet β b) : ℂ :=
  (Contact1655.ordP (Contact1655.layout (N.val^4))
    (blockCharge false _ * flatD e U.val) (blockCharge false _) []).coeff k

def weightedCoeff (c : supportSet β b → ℝ) (U : supportSet β b) : ℝ :=
  gaugeDensity β b U.val * c U

theorem weighted_nonneg (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (U : supportSet β b) : 0 ≤ weightedCoeff β b c U :=
  mul_nonneg (gauge_nonneg β b U.val) (hc U)

theorem weighted_norm (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (U : supportSet β b) : ‖(weightedCoeff β b c U : ℂ)‖ = weightedCoeff β b c U := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg β b c hc U)]

/-- With the physical reciprocal pair, the entire balanced minor is inside
one Haar integral. This identity also works for signed real coefficients. -/
theorem coeff_integral (ha : 0 < a) (bal : es.length = os.length)
    (P : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (k : ℕ) (c : supportSet β b → ℝ)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ)) :
    Integrable (fun U => minorAt (experiment a β b sym e) es os U *
      (weightedCoeff β b c U : ℂ)) (supportMeasure β b) ∧
    P.coeff k = ∫ U, minorAt (experiment a β b sym e) es os U *
      (weightedCoeff β b c U : ℂ) ∂supportMeasure β b := by
  let m := minorAt (experiment a β b sym e) es os
  let f := fun U => weighed β b (fun _ => 1) U * (m U * coeffAt β b e k U)
  have t := law.balanced (reciprocal a ha) bal k
  have i : Integrable f (supportMeasure β b) :=
    good_integrable (supportMeasure β b) (f := f) t.1
  have h : P.coeff k = ∫ U, f U ∂supportMeasure β b := t.2
  have eq : f = (fun U => m U * (weightedCoeff β b c U : ℂ)) := by
    funext U
    dsimp only [f, weighed, weightedCoeff]
    rw [mul_one, hid U, Complex.ofReal_mul, mul_left_comm]
  rw [eq] at i h
  exact ⟨i, h⟩

/-- The vacuum law supplies integrability of the real weighted
coefficient even when the entire integral is zero. -/
theorem vac_integral (ha : 0 < a) (Z : ℂ[X])
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ)) :
    Integrable (weightedCoeff β b c) (supportMeasure β b) ∧
    Z.coeff k = ((∫ U, weightedCoeff β b c U ∂supportMeasure β b) : ℝ) ∧
    ‖Z.coeff k‖ = ∫ U, weightedCoeff β b c U ∂supportMeasure β b := by
  have t : Integrable (fun U => (weightedCoeff β b c U : ℂ)) (supportMeasure β b) ∧
      Z.coeff k = ∫ U, (weightedCoeff β b c U : ℂ) ∂supportMeasure β b := by
    simpa [minorAt, dual, Contact1655.dualRows, Contact1655.minor, Contact1655.lastDet]
      using coeff_integral a β b sym e [] [] ha rfl Z vac k c hid
  have i : Integrable (weightedCoeff β b c) (supportMeasure β b) := by
    simpa only [weighted_norm β b c hc] using t.1.norm
  have h := t.2.trans integral_complex_ofReal
  have pos : 0 ≤ ∫ U, weightedCoeff β b c U ∂supportMeasure β b :=
    integral_nonneg (weighted_nonneg β b c hc)
  refine ⟨i, h, ?_⟩
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos]

/-- An arbitrary variable majorant only needs integrability after weighting.
The norm inequality on the minor implies nonnegativity of the majorant. -/
theorem coeff_majorant (ha : 0 < a) (bal : es.length = os.length)
    (P : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ))
    (q : supportSet β b → ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ q U)
    (hint : Integrable (fun U => q U * weightedCoeff β b c U) (supportMeasure β b)) :
    ‖P.coeff k‖ ≤ ∫ U, q U * weightedCoeff β b c U ∂supportMeasure β b := by
  rw [(coeff_integral a β b sym e es os ha bal P law k c hid).2]
  refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall ?_)
  intro U
  rw [norm_mul, weighted_norm β b c hc U]
  exact mul_le_mul_of_nonneg_right (hminor U) (weighted_nonneg β b c hc U)

theorem coeff_bounded_majorant (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ))
    (q : supportSet β b → ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ q U)
    (hm : Measurable q) (D : ℝ) (hq : ∀ U, q U ≤ D) :
    ‖P.coeff k‖ ≤ ∫ U, q U * weightedCoeff β b c U ∂supportMeasure β b := by
  have i := (vac_integral a β b sym e ha Z vac k c hc hid).1
  apply coeff_majorant a β b sym e es os ha bal P law k c hc hid q hminor
  refine i.bdd_mul (c := D) hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro U
  rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hminor U))]
  exact hq U

/-- Uniform fixed-sector estimate with the exact vacuum coefficient.
No positivity of its integral and no division are required. -/
theorem coeff_bound (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ)) (B : ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ B) :
    ‖P.coeff k‖ ≤ B * ‖Z.coeff k‖ := by
  have t := vac_integral a β b sym e ha Z vac k c hc hid
  have h := coeff_majorant a β b sym e es os ha bal P law k c hc hid
    (fun _ => B) hminor (t.1.const_mul B)
  rw [integral_const_mul, ← t.2.2] at h
  exact h

theorem coeff_zero (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ)) (B : ℝ)
    (hminor : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ B)
    (hz : Z.coeff k = 0) : P.coeff k = 0 := by
  have h := coeff_bound a β b sym e es os ha bal P Z law vac k c hc hid B hminor
  rw [hz, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- A zero vacuum coefficient is equivalent to almost-everywhere vanishing
of its weighted real integrand. This includes the empty support. -/
theorem vac_zero_iff (ha : 0 < a) (Z : ℂ[X])
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ)) :
    Z.coeff k = 0 ↔ weightedCoeff β b c =ᵐ[supportMeasure β b] 0 := by
  have t := vac_integral a β b sym e ha Z vac k c hc hid
  rw [← integral_eq_zero_iff_of_nonneg (weighted_nonneg β b c hc) t.1,
    ← t.2.2, norm_eq_zero]

/-- At zero vacuum weight the insertion vanishes even without a separate
uniform bound on the minor. -/
theorem coeff_zero_of_vacuum (ha : 0 < a) (bal : es.length = os.length)
    (P Z : ℂ[X]) (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ) (c : supportSet β b → ℝ) (hc : ∀ U, 0 ≤ c U)
    (hid : ∀ U, coeffAt β b e k U = (c U : ℂ))
    (hz : Z.coeff k = 0) : P.coeff k = 0 := by
  have h := (vac_zero_iff a β b sym e ha Z vac k c hc hid).mp hz
  rw [(coeff_integral a β b sym e es os ha bal P law k c hid).2]
  apply integral_eq_zero_of_ae
  exact h.mono fun U hU => by
    change weightedCoeff β b c U = 0 at hU
    simp only [hU, Complex.ofReal_zero, mul_zero, Pi.zero_apply]

#print axioms weighted_nonneg
#print axioms weighted_norm
#print axioms coeff_integral
#print axioms vac_integral
#print axioms coeff_majorant
#print axioms coeff_bounded_majorant
#print axioms coeff_bound
#print axioms coeff_zero
#print axioms vac_zero_iff
#print axioms coeff_zero_of_vacuum

end Moment1655
