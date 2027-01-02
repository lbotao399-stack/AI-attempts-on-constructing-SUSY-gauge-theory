import TargetThinPressure.TwoRows

/-! A common skew matrix can already contain unrelated sources. Subtract the two opposite perturbations before taking absolute values. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

open TargetThinAnnihilator

def probe (A : Matrix ι ι ℂ) (P : List ι) : ℂ :=
  berezinOn (gaussianOn A * word P)

theorem probe_add (A : Matrix ι ι ℂ) (P : List ι) (i j : ι) (z : ℂ) :
    probe (A + edge i j z) P = probe A P + z * probe A (i :: j :: P) := by
  simp only [probe,gauss_sum,gaussian_edge, word, List.map_cons, List.prod_cons,
    mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, mul_assoc,
    map_add, map_smul, smul_eq_mul]

theorem central (A : Matrix ι ι ℂ) (P : List ι) (i j : ι) (z : ℂ) :
    probe (A + edge i j z) P - probe (A + edge i j (-z)) P =
      2 * z * probe A (i :: j :: P) := by
  rw [probe_add,probe_add]
  ring

theorem two_probes (A : Matrix ι ι ℂ) (P : List ι) (i j : ι)
    {x L V : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ V)
    (h : ∀ z : ℂ, ‖z‖ = x → ‖probe (A + edge i j z) P‖ * V ≤ L) :
    x * (‖probe A (i :: j :: P)‖ * V) ≤ L := by
  have a : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx]
  have b := add_le_add (h x a) (h (-(x:ℂ)) (by rw [norm_neg,a]))
  rw [← add_mul] at b
  have e := (mul_le_mul_of_nonneg_right
    (norm_sub_le (probe (A + edge i j (x:ℂ)) P) (probe (A + edge i j (-(x:ℂ))) P)) hv).trans b
  rw [central,norm_mul,norm_mul,a,Complex.norm_ofNat] at e
  linarith only [e]

end
end TargetThinPressure

#print axioms TargetThinPressure.probe
#print axioms TargetThinPressure.probe_add
#print axioms TargetThinPressure.central
#print axioms TargetThinPressure.two_probes
