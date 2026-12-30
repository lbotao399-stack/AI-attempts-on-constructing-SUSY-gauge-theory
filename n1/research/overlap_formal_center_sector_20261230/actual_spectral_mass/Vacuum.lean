import Factor

/-! Intrinsic source-free statements, independent of choices of eigenbasis. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock Majorana1655
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {N : Side}
def zeroPairs (U : Bkg N) := kernelDim U 0 / 2

theorem nullity (U : Bkg N) (h : PlaqBound matter U (1/60)) (n : ℕ)
    (even : N.val = 2*n) : kernelDim U 0 = 2 * zeroPairs U := by
  rw [zeroPairs,Nat.mul_div_cancel' (even_iff_two_dvd.mp (kernel_pairs U h n even 0).1)]

theorem massive_phys (e : Order N) (U : Bkg N) (m : ℂ) :
    (massive e U m).det =
      (m • (1 : Op (Model N)) + (1-m) • (rotated axes U).overlap).det := by
  have eq : massive e U m = pull e (m • (1 : Op (Model N)) + (1-m) • (rotated axes U).overlap) := by
    rw [massive,dir,← pull_one e]
    rfl
  rw [eq,Physical.pull,Matrix.det_submatrix_equiv_self]

theorem physical_square (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℂ) :
    (pf (realMass e axes U m) Finset.univ)^2 =
      (m • (1 : Op (Model N)) + (1-m) • (rotated axes U).overlap).det :=
  (vacuum_square e U h n even m).trans (massive_phys e U m)

theorem actual_product (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    ∃ z : Modes N, resolves e U z ∧
      (∀ i, (z i).re = Complex.normSq (z i)) ∧
      (∀ a, multiplicity z a = kernelDim U a) ∧
      (∀ a, Even (kernelDim U a) ∧ kernelDim U (star a) = kernelDim U a) ∧
      (∀ a ∈ upper z, 0 < q a ∧ q a < 1) ∧
      (∀ m : ℂ, pf (realMass e axes U m) Finset.univ =
        m ^ zeroPairs U * ∏ a ∈ upper z,
          ((q a : ℂ) + (1 - (q a : ℂ))*m^2) ^ (kernelDim U a / 2)) ∧
      mass (vacuumExpansion e U) (unitAt (zeroPairs U)) =
        ∏ a ∈ upper z, (q a : ℂ) ^ (kernelDim U a / 2) := by
  obtain ⟨z,hz⟩ := resolve e U h
  have hc := circle e U h z hz
  refine ⟨z,hz,hc,count e U z hz,kernel_pairs U h n even,
    fun _ ha => upper_q z hc ha,factor e U h n even z hz,?_⟩
  rw [← vacuum_coeff,factor_poly e U h n even z hz,zeroPairs,← count e U z hz 0,spectral_lead]
  simp only [count e U z hz]

theorem vacuum_paired (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) (m : ℂ) :
    vacuum e U m = paired z m := by
  rw [← vacuum_eval e U h n even,factor_poly e U h n even z hz,spectralPoly_eval]

theorem vacuum_interval (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (vacuum e U m).im = 0 ∧ 0 ≤ (vacuum e U m).re ∧ (vacuum e U m).re ≤ 1 := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [vacuum_paired e U h n even z hz]
  exact paired_interval z (circle e U h z hz) m hm h1

theorem vacuum_positive (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℝ) (hm : 0 < m) :
    0 < (vacuum e U m).re := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [vacuum_paired e U h n even z hz]
  exact paired_pos_of_pos z (circle e U h z hz) m hm

theorem vacuum_sign (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℂ) :
    vacuum e U (-m) = (-1 : ℂ)^zeroPairs U * vacuum e U m := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [factor e U h n even z hz,factor e U h n even z hz,
      show -m = (-1 : ℂ) * m by ring,mul_pow,neg_one_mul,mul_assoc]
  simp only [neg_sq,zeroPairs]

def coeffAt (e : Order N) (j : ℕ) (U : Bkg N) :=
  mass (vacuumExpansion e U) (unitAt j)

theorem coeff_nonnegative (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (j : ℕ) :
    (coeffAt e j U).im = 0 ∧ 0 ≤ (coeffAt e j U).re := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [coeffAt,← vacuum_coeff,factor_poly e U h n even z hz]
  exact spectral_coeff z (circle e U h z hz) j

theorem coeff_below (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (j : ℕ) (hj : j < zeroPairs U) :
    coeffAt e j U = 0 := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [coeffAt,← vacuum_coeff,factor_poly e U h n even z hz]
  exact spectral_below z j (by rw [count e U z hz]; exact hj)

theorem coeff_parity (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (j : ℕ) (hj : j % 2 ≠ zeroPairs U % 2) :
    coeffAt e j U = 0 := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [coeffAt,← vacuum_coeff,factor_poly e U h n even z hz]
  exact spectral_parity z j (by rw [count e U z hz]; exact hj)

theorem coeff_leading (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    0 < (coeffAt e (zeroPairs U) U).re := by
  obtain ⟨z,hz⟩ := resolve e U h
  rw [coeffAt,← vacuum_coeff,factor_poly e U h n even z hz,zeroPairs,← count e U z hz 0]
  exact spectral_lead_pos z (circle e U h z hz)

theorem constant_term (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) : coeffAt e 0 U = vacuum e U 0 := by
  rw [coeffAt,← vacuum_coeff,Polynomial.coeff_zero_eq_eval_zero,vacuum_eval e U h n even]

theorem vacuum_zero_iff (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) : vacuum e U 0 = 0 ↔ 0 < kernelDim U 0 := by
  rw [← constant_term e U h n even,nullity U h n even]
  by_cases k : zeroPairs U = 0
  · have ha := coeff_leading e U h n even
    rw [k] at ha
    have ne : coeffAt e 0 U ≠ 0 := fun eq => by simp [eq] at ha
    simp [k,ne]
  · rw [coeff_below e U h n even 0 (by omega)]
    simp [Nat.pos_of_ne_zero k]

#print axioms nullity
#print axioms massive_phys
#print axioms physical_square
#print axioms actual_product
#print axioms vacuum_paired
#print axioms vacuum_interval
#print axioms vacuum_positive
#print axioms vacuum_sign
#print axioms coeff_nonnegative
#print axioms coeff_below
#print axioms coeff_parity
#print axioms coeff_leading
#print axioms constant_term
#print axioms vacuum_zero_iff
end Actual1655.Spectral
