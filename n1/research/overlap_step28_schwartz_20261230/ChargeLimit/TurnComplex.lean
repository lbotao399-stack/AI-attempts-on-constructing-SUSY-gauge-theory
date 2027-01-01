import ChargeLimit.TreeGauge

/-! Holomorphic complexification of the ordered physical Pauli chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

abbrev Triple := Fin 3 → ℂ
abbrev Color := Matrix (Fin 3) (Fin 3) ℂ

def axis (a : Fin 3) (z : ℂ) : Mat :=
  Complex.cos ((-1/2)*z) • 1 + (Complex.I * Complex.sin ((-1/2)*z)) • pauli a

def plus (u : Triple) := axis 0 (u 0) * axis 1 (u 1) * axis 2 (u 2)

def minus (u : Triple) := axis 2 (-u 2) * (axis 1 (-u 1) * axis 0 (-u 0))

def color (u : Triple) : Color :=
  Matrix.of fun a b => (1/2:ℂ) * Matrix.trace (pauli a * (plus u * pauli b * minus u))

def ray (v : Vec) (z : ℂ) : Triple := fun a => (v a:ℂ) * z

lemma real_axis (a : Fin 3) (s t : ℝ) :
    axis a ((s:ℂ) * t) = (Tree.axis a s t).val := by
  simp only [axis,Tree.axis,Adapter.old,arc,Complex.ofReal_cos,Complex.ofReal_sin,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat]

lemma inverse_axis (a : Fin 3) (s t : ℝ) :
    axis a (-((s:ℂ) * t)) = star (Tree.axis a s t).val := by
  rw [← mul_neg,← Complex.ofReal_neg,real_axis]
  simp only [Tree.axis,Adapter.old,arc,mul_neg,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg,star_add,star_smul,star_mul,star_one,pauli_adjoint,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I]
  rw [mul_comm _ Complex.I]

lemma real_color (v : Vec) (t : ℝ) : color (ray v t) = adjoint (Tree.chart v t) := by
  have he : plus (ray v t) = (Tree.chart v t).val := by
    simp only [plus,ray,real_axis]
    rfl
  have hh : minus (ray v t) = star (Tree.chart v t).val := by
    simp only [minus,ray,inverse_axis]
    change _ = star ((Tree.axis 0 (v 0) t).val * (Tree.axis 1 (v 1) t).val *
      (Tree.axis 2 (v 2) t).val)
    rw [star_mul,star_mul]
  rw [color,he,hh]
  rfl

lemma ray_zero (v : Vec) : ray v 0 = 0 := by ext; simp [ray]

lemma color_zero : color 0 = 1 := by
  have h := real_color (0:Vec) 0
  rw [Complex.ofReal_zero,ray_zero,(Tree.realize 0).initial,adjoint_one] at h
  exact h

end ChargeLimit.ComplexLink
