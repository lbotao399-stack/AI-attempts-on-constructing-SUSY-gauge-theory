import PathMaximum.Join

/-! Product densities remain normalized. The same product is used for both the stopped estimate and source integrals. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}
local notation "pp" => product p q
local notation "aa" => finish a b
local notation "hh" => highest a h k
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : Law μ p a h) (R : Law ν q b k)

include L R in
theorem mass (x : X) : (∫ w, pp x w ∂μ.prod ν) = 1 := by
  rw [integral_prod _ (integrable (data L.toData R.toData) x)]
  simp only [product,integral_const_mul,R.mass,mul_one,L.mass]

include R in
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace X] in
theorem conditional (x : X) (y : Y) (t : ℝ) (hp : 0 ≤ p x y) :
    (∫ z, pp x (y,z) * Real.exp (cap t (aa x (y,z)) (hh x (y,z))) ∂ν) ≤
      p x y * Real.exp (cap t (a x y) (h x y)) := by
  simp only [product,finish,highest,cap_split]
  by_cases e : t ≤ h x y
  · simp only [if_pos e,integral_mul_const,integral_const_mul,R.mass,mul_one,cap]
    exact le_rfl
  simp only [if_neg e,Real.exp_add]
  have f (z : Z) : p x y * q y z * (Real.exp (a x y) *
      Real.exp (cap (t-a x y) (b y z) (k y z))) =
      p x y * Real.exp (a x y) * (q y z * Real.exp (cap (t-a x y) (b y z) (k y z))) := by ring
  simp_rw [f]
  rw [integral_const_mul,cap,if_neg e]
  exact mul_le_of_le_one_right (mul_nonneg hp (Real.exp_pos _).le) (R.stopped _ _)

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.mass
#print axioms XuGap.PathMaximum.conditional
