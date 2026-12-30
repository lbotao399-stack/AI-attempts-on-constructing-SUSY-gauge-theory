import Vacuum
import Counting

/-! Endpoint count, sharp polynomial degree and the stripped D11 reading.
The removable power is bounded by the actual zero-pair count. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral
variable {N : Side}

theorem actual_quartets (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (z : Modes N) (hz : resolves e U z) :
    12*N.val^4 = kernelDim U 0 + kernelDim U 1 +
      4 * ∑ a ∈ upper z, kernelDim U a / 2 := by
  obtain ⟨he,hc⟩ := degeneracy e U h n even z hz
  simpa only [Slots,Fintype.card_fin,count e U z hz] using
    spectral_quartets z (circle e U h z hz) he hc

theorem half_size (N : Side) : Fintype.card (Slots (N.val^4)) / 2 = 6*N.val^4 := by
  simp only [Slots,Fintype.card_fin]
  omega

theorem actual_degree (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    (vacuumPoly e U).natDegree = 6*N.val^4 - kernelDim U 1 / 2 := by
  obtain ⟨z,hz⟩ := resolve e U h
  obtain ⟨he,hc⟩ := degeneracy e U h n even z hz
  rw [factor_poly e U h n even z hz,spectral_degree_eq z (circle e U h z hz) he hc,
      half_size,count e U z hz]

theorem coeff_sum (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    ∑ i ∈ Finset.range (6*N.val^4+1), coeffAt e i U = 1 := by
  have deg : (vacuumPoly e U).natDegree < 6*N.val^4 + 1 := by
    rw [actual_degree e U h n even]
    omega
  have p := Polynomial.eval_eq_sum_range' deg (1:ℂ)
  rw [vacuum_eval e U h n even,vacuum_one e U n even] at p
  simpa only [coeffAt,vacuum_coeff,one_pow,mul_one] using p.symm

theorem mass_bounds (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    m^(6*N.val^4) ≤ (vacuum e U m).re ∧ (vacuum e U m).re ≤ m^zeroPairs U := by
  obtain ⟨z,hz⟩ := resolve e U h
  obtain ⟨he,hc⟩ := degeneracy e U h n even z hz
  have cir := circle e U h z hz
  rw [vacuum_paired e U h n even z hz]
  have lower := paired_lower z cir he hc m hm h1
  have upper := paired_order_upper z cir m hm h1
  rw [half_size] at lower
  rw [count e U z hz] at upper
  exact ⟨lower,upper⟩

def stripped (e : Order N) (U : Bkg N) (k : ℕ) (m : ℝ) : ℝ :=
  if m = 0 then (coeffAt e k U).re else (vacuum e U m).re / m^k

theorem stripped_interval (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (k : ℕ) (hk : k ≤ zeroPairs U)
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    0 ≤ stripped e U k m ∧ stripped e U k m ≤ 1 := by
  unfold stripped
  split
  · refine ⟨(coeff_nonnegative e U h n even k).2,?_⟩
    rcases hk.eq_or_lt with eq | lt
    · obtain ⟨z,hz⟩ := resolve e U h
      rw [eq,coeffAt,← vacuum_coeff,factor_poly e U h n even z hz,zeroPairs,
          ← count e U z hz 0,spectral_lead]
      have r : (∏ a ∈ upper z, (q a : ℂ) ^ (multiplicity z a / 2)) =
          ((∏ a ∈ upper z, q a ^ (multiplicity z a / 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [r,Complex.ofReal_re]
      have hp := fun a ha => upper_q z (circle e U h z hz) (a:=a) ha
      exact Finset.prod_le_one (fun a ha => pow_nonneg (hp a ha).1.le _)
        (fun a ha => pow_le_one₀ (hp a ha).1.le (hp a ha).2.le)
    · rw [coeff_below e U h n even k lt,Complex.zero_re]
      exact zero_le_one
  · next ne =>
      have pos := lt_of_le_of_ne hm (Ne.symm ne)
      refine ⟨(div_pos (vacuum_positive e U h n even m pos) (pow_pos pos k)).le,?_⟩
      exact (div_le_one (pow_pos pos k)).mpr
        ((mass_bounds e U h n even m hm h1).2.trans (pow_le_pow_of_le_one hm h1 hk))

#print axioms actual_quartets
#print axioms half_size
#print axioms actual_degree
#print axioms coeff_sum
#print axioms mass_bounds
#print axioms stripped_interval
end Actual1655.Spectral
