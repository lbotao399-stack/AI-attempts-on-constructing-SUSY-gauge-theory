import ReadingFit.Degree

/-! The four-dimensional Wilson dispersion is at least one at every real momentum. We use the Euclidean bilinear square. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

abbrev Vector4 := Fin 4 → ℝ

def sq (v : Vector4) := ∑ μ, v μ ^ 2

def kappa (q : Vector4) := (∑ μ, (1 - cos (q μ))) - 1

def rad (q : Vector4) := kappa q ^ 2 + sq (fun μ => sin (q μ))

def omegaW (q : Vector4) := √(rad q)

theorem square_bound (x : Vector4) (hx : ∀ μ, 0 ≤ x μ) :
    sq x ≤ (∑ μ, x μ)^2 := by
  rw [sq,pow_two,Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=x) (fun i _ => hx i) (Finset.mem_univ μ)) (hx μ)

theorem rad_id (q : Vector4) :
    rad q = 1 + (∑ μ, (1 - cos (q μ)))^2 - sq (fun μ => 1 - cos (q μ)) := by
  let r := fun μ => 1 - cos (q μ)
  have e : sq (fun μ => sin (q μ)) = 2 * (∑ μ, r μ) - sq r := by
    unfold sq
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp [r]
    nlinarith [Real.sin_sq_add_cos_sq (q μ)]
  rw [rad,e]
  unfold kappa r
  ring

theorem rad_ge (q : Vector4) : 1 ≤ rad q := by
  have h := square_bound (fun μ => 1-cos (q μ))
    (fun μ => sub_nonneg.mpr (Real.cos_le_one _))
  rw [rad_id]
  linarith

theorem omega_ge (q : Vector4) : 1 ≤ omegaW q :=
  Real.le_sqrt_of_sq_le (by rw [one_pow]; exact rad_ge q)

theorem omega_sq (q : Vector4) : omegaW q ^ 2 = rad q :=
  Real.sq_sqrt (zero_le_one.trans (rad_ge q))

end ReadingFit

#print axioms ReadingFit.square_bound
#print axioms ReadingFit.rad_id
#print axioms ReadingFit.rad_ge
#print axioms ReadingFit.omega_ge
#print axioms ReadingFit.omega_sq
