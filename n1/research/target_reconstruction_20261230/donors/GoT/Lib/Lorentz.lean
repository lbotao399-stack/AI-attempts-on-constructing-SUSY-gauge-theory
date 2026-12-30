import GoT.Lib.Terms

/-!
# Lorentz maps on points and momenta

Group law, invariance of the Minkowski form `mdot`, `lorE A` as a continuous linear equivalence, and
a boost that brings a momentum of small mass to small energy. From the proof of `CutToGap`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace FourierTransform Manifold

open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Lorentz

open PoincareRep

/-! ## The symbol is a Fourier transform -/

/-- The Minkowski form. -/
def mdot (x p : E4) : ℝ := x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ

theorem symbol_eq (f : Test) (p : E4) : symbol f p = ∫ x, f x * cexp (I * (mdot x p : ℂ)) := rfl

/-! ## Boosts -/

theorem mink_entries (x : E4) : mink x 0 0 = ((x 0 + x 3 : ℝ) : ℂ) ∧ mink x 1 1 = ((x 0 - x 3 : ℝ) : ℂ) ∧
    mink x 0 1 = ⟨x 1, -x 2⟩ ∧ mink x 1 0 = ⟨x 1, x 2⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mink, pauli, Fin.sum_univ_four, Complex.ext_iff]
  ring

theorem det_mink (x : E4) : (mink x).det = ((x 0 ^ 2 - spaceSq x : ℝ) : ℂ) := by
  obtain ⟨a, b, c, d⟩ := mink_entries x
  rw [Matrix.det_fin_two, a, b, c, d]
  apply Complex.ext <;> simp [spaceSq, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, -ofReal_add, -ofReal_sub] 
  · ring
  · ring

theorem lorentz_sq (A : SL2) (x : E4) :
    lorentz A x 0 ^ 2 - spaceSq (lorentz A x) = x 0 ^ 2 - spaceSq x := by
  have := det_mink (lorentz A x)
  rw [mink_lorentz, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, A.2, det_mink] at this
  simp only [star_one, one_mul, mul_one] at this
  exact_mod_cast this.symm

theorem mdot_pol (x p : E4) : mdot x p = (((x + p) 0 ^ 2 - spaceSq (x + p)) -
    (x 0 ^ 2 - spaceSq x) - (p 0 ^ 2 - spaceSq p)) / 2 := by
  simp [mdot, spaceSq, Fin.sum_univ_three]
  ring

theorem mdot_lorentz (A : SL2) (x p : E4) : mdot (lorentz A x) (lorentz A p) = mdot x p := by
  rw [mdot_pol, ← map_add, lorentz_sq, lorentz_sq, lorentz_sq, ← mdot_pol]

theorem mink_inj {x y : E4} (h : mink x = mink y) : x = y := by
  obtain ⟨a, b, c, d⟩ := mink_entries x
  obtain ⟨a', b', c', d'⟩ := mink_entries y
  rw [h] at a b c d
  have a := ofReal_injective (a'.symm.trans a)
  have b := ofReal_injective (b'.symm.trans b)
  have c := Complex.ext_iff.mp (c'.symm.trans c)
  have c1 : y 1 = x 1 := c.1
  have c2 : -y 2 = -x 2 := c.2
  ext i
  fin_cases i <;> simp <;> linarith

theorem lorentz_mul (A B : SL2) (x : E4) : lorentz A (lorentz B x) = lorentz (A * B) x := by
  apply mink_inj
  rw [mink_lorentz, mink_lorentz, mink_lorentz, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem lorentz_one (x : E4) : lorentz 1 x = x := by
  apply mink_inj
  rw [mink_lorentz]; simp

/-- The Lorentz map as an equivalence. -/
def lorE (A : SL2) : E4 ≃L[ℝ] E4 := LinearEquiv.toContinuousLinearEquiv
  (LinearEquiv.ofLinear (lorentz A) (lorentz A⁻¹)
    (by ext1 x; simp [lorentz_mul, lorentz_one]) (by ext1 x; simp [lorentz_mul, lorentz_one]))

theorem lorentz_time (A : SL2) (x : E4) :
    ((2 * lorentz A x 0 : ℝ) : ℂ) = (A.1 * mink x * A.1ᴴ) 0 0 + (A.1 * mink x * A.1ᴴ) 1 1 := by
  obtain ⟨a, b, -, -⟩ := mink_entries (lorentz A x)
  rw [← mink_lorentz, a, b]
  push_cast; ring

end GoT.Lorentz
