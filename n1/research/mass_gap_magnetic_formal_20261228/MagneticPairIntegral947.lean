import Mathlib

/-!
The actual iterated-integral algebra of the magnetic paired Gram kernel.
The four real cross coordinates and diagonal entries are integrable
functions with frame-orthonormality integrals (1,1,0,0,0,0).
No matrix spectral theorem or Fubini needed for this iterated integral.
-/

open MeasureTheory

namespace XuGap.MagneticPairIntegral947

variable {X : Type*} [MeasurableSpace X]

/-- The pair kernel in the original paired basis, as six real functions. -/
def pairKernel (a b f1 f2 f3 f4 : X → ℝ) (x y : X) : ℝ :=
  a x * b y + b x * a y -
    2*(f1 x*f1 y + f2 x*f2 y + f3 x*f3 y + f4 x*f4 y)

/-- For fixed real coefficients, the four-coordinate dot product is integrable
and its integral is the corresponding linear combination of integrals. -/
theorem integral_dot4
    (μ : Measure X) (f1 f2 f3 f4 : X → ℝ)
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ)
    (c1 c2 c3 c4 : ℝ) :
    (∫ y, c1*f1 y+c2*f2 y+c3*f3 y+c4*f4 y ∂μ) =
      c1*(∫ y, f1 y ∂μ)+c2*(∫ y, f2 y ∂μ)+
      c3*(∫ y, f3 y ∂μ)+c4*(∫ y, f4 y ∂μ) := by
  have h1234 := integral_add (((h1.const_mul c1).add
      (h2.const_mul c2)).add (h3.const_mul c3)) (h4.const_mul c4)
  have h123 := integral_add ((h1.const_mul c1).add
      (h2.const_mul c2)) (h3.const_mul c3)
  have h12 := integral_add (h1.const_mul c1) (h2.const_mul c2)
  simp only [Pi.add_apply] at h1234 h123 h12
  rw [h1234,h123,h12]
  simp only [integral_const_mul]

/-- Orthonormality of the two paired columns yields a total mixed Gram
integral exactly 2, before any positive-pair selection. -/
theorem pairKernel_total
    (μ : Measure X) (a b f1 f2 f3 f4 : X → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ)
    (ha0 : (∫ x, a x ∂μ) = 1)
    (hb0 : (∫ x, b x ∂μ) = 1)
    (h10 : (∫ x, f1 x ∂μ) = 0)
    (h20 : (∫ x, f2 x ∂μ) = 0)
    (h30 : (∫ x, f3 x ∂μ) = 0)
    (h40 : (∫ x, f4 x ∂μ) = 0) :
    (∫ x, (∫ y, pairKernel a b f1 f2 f3 f4 x y ∂μ) ∂μ) = 2 := by
  have hinner (x : X) :
      (∫ y, pairKernel a b f1 f2 f3 f4 x y ∂μ) = a x + b x := by
    unfold pairKernel
    have hdot :
        Integrable (fun y =>
          f1 x*f1 y+f2 x*f2 y+f3 x*f3 y+f4 x*f4 y) μ :=
      (((h1.const_mul (f1 x)).add (h2.const_mul (f2 x))).add
        (h3.const_mul (f3 x))).add (h4.const_mul (f4 x))
    have hs := integral_sub ((hb.const_mul (a x)).add
      (ha.const_mul (b x))) (hdot.const_mul 2)
    simp only [Pi.add_apply] at hs
    rw [hs, integral_add (hb.const_mul (a x)) (ha.const_mul (b x)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_dot4 μ f1 f2 f3 f4 h1 h2 h3 h4]
    simp [ha0,hb0,h10,h20,h30,h40]
  simp_rw [hinner]
  rw [integral_add ha hb, ha0, hb0]
  norm_num

end XuGap.MagneticPairIntegral947

#print axioms XuGap.MagneticPairIntegral947.integral_dot4
#print axioms XuGap.MagneticPairIntegral947.pairKernel_total
