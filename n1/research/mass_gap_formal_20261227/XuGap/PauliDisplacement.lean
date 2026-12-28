import XuGap.RayPosition

/-!
# Reading a spatial or temporal displacement on a null direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def cartRead (W : SpinSlot → V) (w : Momentum) : V :=
  ∑ j, (w j : ℂ) • pauliRead j W

theorem cartRead_add (W : SpinSlot → V) (x y : Momentum) :
    cartRead W (x+y) = cartRead W x + cartRead W y := by
  simp [cartRead,add_smul,Finset.sum_add_distrib]

theorem cartRead_scale (W : SpinSlot → V) (c : ℝ) (x : Momentum) :
    cartRead W (c • x) = (c:ℂ) • cartRead W x := by
  rw [cartRead,cartRead,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (↑(c * x i) : ℂ) • _ = _
  rw [Complex.ofReal_mul,smul_smul]

theorem spinRay_upper (t : WeylPair) :
    (spinRay t 1 : ℂ) / 2 + Complex.I * (spinRay t 2 : ℂ) / 2 = t 0 * conj (t 1) := by
  apply Complex.ext <;> simp [spinRay,Complex.mul_re,Complex.mul_im] <;> ring

theorem spinRay_lower (t : WeylPair) :
    (spinRay t 1 : ℂ) / 2 - Complex.I * (spinRay t 2 : ℂ) / 2 = t 1 * conj (t 0) := by
  apply Complex.ext <;> simp [spinRay,Complex.mul_re,Complex.mul_im]
  ring

theorem cartRead_ray (W : SpinSlot → V) (t : WeylPair) :
    cartRead W (spinRay t) =
      spinEval t (fun i => spinEval (conj t) (fun j => W (i,j))) := by
  have a : (spinRay t 0 : ℂ) = t 0 * conj (t 0) + t 1 * conj (t 1) := by
    simp [spinRay,Complex.mul_conj]
  have b : (spinRay t 3 : ℂ) = t 0 * conj (t 0) - t 1 * conj (t 1) := by
    simp [spinRay,Complex.mul_conj]
  rw [cartRead, Fin.sum_univ_four]
  simp only [spinEval,smul_add,smul_smul,Pi.star_apply]
  change _ = ((t 0*conj (t 0)) • W (0,0) + (t 0*conj (t 1)) • W (0,1)) +
    ((t 1*conj (t 0)) • W (1,0) + (t 1*conj (t 1)) • W (1,1))
  rw [← spinRay_upper,← spinRay_lower,a,b]
  rw [show pauliRead 0 W = (1/2:ℂ) • (W (0,0) + W (1,1)) from rfl,
      show pauliRead 1 W = (1/2:ℂ) • (W (0,1) + W (1,0)) from rfl,
      show pauliRead 2 W = (Complex.I/2) • (W (0,1) - W (1,0)) from rfl,
      show pauliRead 3 W = (1/2:ℂ) • (W (0,0) - W (1,1)) from rfl]
  module

#print axioms XuGap.cartRead_add
#print axioms XuGap.cartRead_scale
#print axioms XuGap.spinRay_upper
#print axioms XuGap.spinRay_lower
#print axioms XuGap.cartRead_ray

end XuGap
