import Integral
import Extract

/-! Haar integration of fixed-row coefficients in either color basis. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Majorana1655 MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport
variable {N : Side}

def portExpansion (e : Site N ≃ Fin (N.val^4)) (rows : List (Model N → ℂ))
    (left : Bool) (d : ℕ) (U : Bkg N) : Expansion ℂ d :=
  numerator left (startMatrix e U) (endMatrix e U) d
    (pullRows e (rows.map (portRow axes))) (ascending (N.val^4))

def realExpansion (e : Site N ≃ Fin (N.val^4)) (rows : List (Model N → ℂ))
    (left : Bool) (d : ℕ) (U : Bkg N) : Expansion ℂ d :=
  numerator left (realStart e U) (blockCharge false (N.val^4)) d
    (pullRows e rows) (ascending (N.val^4))

def sameIntegral (N : Side) (f g : Bkg N → ℂ) : Prop :=
  Integrable f (linkHaar N) ∧ Integrable g (linkHaar N) ∧
    (∫ U, f U ∂linkHaar N) = ∫ U, g U ∂linkHaar N

theorem same_of_support (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (f g : Bkg N → ℂ) (eq : Set.EqOn f g (tsupport (gaugeDensity β b)))
    (cont : ContinuousOn g (tsupport (gaugeDensity β b))) :
    sameIntegral N (weighted β b f) (weighted β b g) := by
  have h : weighted β b f = weighted β b g := by
    funext U
    by_cases hz : gaugeDensity β b U = 0
    · simp [weighted,hz]
    rw [weighted,weighted,eq (subset_closure (Function.mem_support.mpr hz))]
  rw [h]
  have hi := weighted_integrable β b g cont
  exact ⟨hi,hi,rfl⟩

theorem polynomial_on (β : ℝ) (b : Site N → Axis → Axis → Bool) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (m : ℂ) :
    ContinuousOn (fun U => rawPolynomial (portExpansion e rows left d U) m)
      (tsupport (gaugeDensity β b)) := by
  apply (top_on _ (fun U h => (support_safe β b sym U h).2.1)
    e m left (rows.map (portRow axes))).congr
  intro U h
  exact (adjoint_client U (support_cap β b sym U h) n even e (rows.map (portRow axes))
    left d (by rw [List.length_map,size]) m).2.1.symm

theorem coefficient_integrals (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ) :
    let p := realExpansion e rows left d
    let q := portExpansion e rows left d
    sameIntegral N (weighted β b (fun U => saturation (p U) g))
      (weighted β b (fun U => saturation (q U) g)) ∧
    sameIntegral N (weighted β b (fun U => mass (p U) g))
      (weighted β b (fun U => mass (q U) g)) := by
  have cont := saturation_on _ _ (polynomial_on β b sym n even e rows left d size)
  dsimp only
  constructor
  · exact same_of_support β b _ _ (fun U h =>
      (support_tests β b sym U h n even e rows left d size g).1) (cont g)
  · apply same_of_support β b _ _ (fun U h =>
      (support_tests β b sym U h n even e rows left d size g).2)
    exact mass_test_on _ _ (polynomial_on β b sym n even e rows left d size) g

/-- The finite polynomial may be integrated coefficient by coefficient.
The weights are the raw m^j (1-m)^(d-j), without a binomial prefactor. -/
theorem integrated_polynomial (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (m : ℂ) :
    (∫ U, weighted β b (value (fun V => realMass e axes V m) e left rows) U ∂linkHaar N) =
      ∑ j ∈ Finset.range (d+1),
        (∫ U, weighted β b (fun V => saturation (portExpansion e rows left d V)
          (unitAt j)) U ∂linkHaar N) * (m^j * (1-m)^(d-j)) := by
  let a := fun j => weighted β b (fun V => saturation (portExpansion e rows left d V) (unitAt j))
  let w := fun j => m^j * (1-m)^(d-j)
  have each : ∀ j, Integrable (a j) (linkHaar N) := fun j =>
    (coefficient_integrals β b sym n even e rows left d size (unitAt j)).1.2.1
  have eq : weighted β b (value (fun V => realMass e axes V m) e left rows) =
      (fun U => ∑ j ∈ Finset.range (d+1), a j U * w j) := by
    funext U
    by_cases hz : gaugeDensity β b U = 0
    · simp [a,weighted,hz]
    have h : U ∈ tsupport (gaugeDensity β b) := subset_closure (Function.mem_support.mpr hz)
    have ht := (support_client β b sym U h n even e rows left d size m).2.1
    rw [weighted,value,ht,rawPolynomial,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
  rw [eq,integral_finsetSum _ (show ∀ j ∈ Finset.range (d+1),
    Integrable (fun U => a j U * w j) (linkHaar N) from fun j _ => (each j).mul_const _)]
  exact Finset.sum_congr rfl (fun j _ => integral_mul_const (w j) (a j))

/-- The linear mass coefficient includes the derivative of (1-m)^d.
This formula concerns fixed rows. -/
theorem integrated_first (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) :
    let p := realExpansion e rows left d
    let q := portExpansion e rows left d
    (∫ U, weighted β b (fun V => mass (p V) (unitAt 1)) U ∂linkHaar N) =
    (∫ U, weighted β b (fun V => saturation (q V) (unitAt 1)) U ∂linkHaar N) -
      (d : ℂ) * (∫ U, weighted β b (fun V => saturation (q V) (unitAt 0)) U ∂linkHaar N) := by
  let q := portExpansion e rows left d
  let a := fun j => weighted β b (fun V => saturation (q V) (unitAt j))
  have eq : weighted β b (fun V => mass (q V) (unitAt 1)) =
      fun U => a 1 U - (d : ℂ) * a 0 U := by
    funext U
    simp only [a,weighted,coefficient_one,polynomial_zero,mul_sub,mul_left_comm]
  have h := coefficient_integrals β b sym n even e rows left d size
  have hi : ∀ j, Integrable (a j) (linkHaar N) := fun j => (h (unitAt j)).1.2.1
  dsimp only
  rw [(h (unitAt 1)).2.2.2,eq,integral_sub (hi 1) ((hi 0).const_mul (d : ℂ)),
    integral_const_mul]

#print axioms same_of_support
#print axioms polynomial_on
#print axioms coefficient_integrals
#print axioms integrated_polynomial
#print axioms integrated_first
end Actual1655.Transport
