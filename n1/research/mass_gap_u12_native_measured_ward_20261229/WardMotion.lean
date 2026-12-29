import XuGap.WardDerivative
import XuGap.WardGaugeMatrix

/-!
# Differentiating words by moving linear tests

No norm or inner product is chosen on the exterior algebra. Only scalar
functions of a real variable are differentiated. This permits the functional
and all its inputs to depend on the same gauge curve.
-/

noncomputable section
open Finset
namespace XuGap.Measured

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Moving (x : ℝ → E) (d : E) (z : ℝ) : Prop :=
  ∀ (W : ℝ → E →ₗ[ℂ] ℂ) (W' : E →ₗ[ℂ] ℂ),
    (∀ y, HasDerivAt (fun t => W t y) (W' y) z) →
      HasDerivAt (fun t => W t (x t)) (W z d + W' (x z)) z

end XuGap.Measured
namespace XuGap.Measured.Moving

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {x y : ℝ → E} {dx dy : E} {z : ℝ}

theorem fixed (a : E) : Moving (fun _ => a) 0 z := by
  intro W W' h
  rw [map_zero,zero_add]
  exact h a

theorem add (hx : Moving x dx z) (hy : Moving y dy z) :
    Moving (fun t => x t + y t) (dx + dy) z := by
  intro W W' h
  simp only [map_add]
  rw [add_add_add_comm]
  exact (hx W W' h).add (hy W W' h)

theorem sub (hx : Moving x dx z) (hy : Moving y dy z) :
    Moving (fun t => x t - y t) (dx - dy) z := by
  intro W W' h
  simp only [map_sub]
  rw [sub_add_sub_comm]
  exact (hx W W' h).sub (hy W W' h)

theorem smul {c : ℝ → ℂ} {dc : ℂ} (hx : Moving x dx z) (hc : HasDerivAt c dc z) :
    Moving (fun t => c t • x t) (c z • dx + dc • x z) z := by
  intro W W' h
  simp only [map_smul,map_add,smul_eq_mul]
  convert hc.mul (hx W W' h) using 1
  ring

theorem sum {ι : Type*} (s : Finset ι) (a : ι → ℝ → E) (b : ι → E)
    (h : ∀ i ∈ s, Moving (a i) (b i) z) :
    Moving (fun t => ∑ i ∈ s, a i t) (∑ i ∈ s, b i) z := by
  intro W W' ht
  simp only [map_sum,← sum_add_distrib]
  apply HasDerivAt.sum
  intro i hi
  exact h i hi W W' ht

theorem map (hx : Moving x dx z) (L : E →ₗ[ℂ] F) :
    Moving (fun t => L (x t)) (L dx) z := by
  intro W W' h
  exact hx (fun t => (W t).comp L) (W'.comp L) (fun a => h (L a))

theorem read (hx : Moving x dx z) (L : E →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => L (x t)) (L dx) z := by
  have h := hx (fun _ => L) 0 (fun a => hasDerivAt_const z (L a))
  simpa only [LinearMap.zero_apply,add_zero] using h

/-- Product rule for a family of operators, checked on fixed arguments. -/
theorem act (hx : Moving x dx z) {A : ℝ → E →ₗ[ℂ] F} {dA : E →ₗ[ℂ] F}
    (ha : ∀ y, Moving (fun t => A t y) (dA y) z) :
    Moving (fun t => A t (x t)) (A z dx + dA (x z)) z := by
  intro W W' h
  have k := hx (fun t => (W t).comp (A t)) ((W z).comp dA + W'.comp (A z))
    (fun y => ha y W W' h)
  simp only [LinearMap.comp_apply,LinearMap.add_apply] at k
  rw [map_add,add_assoc]
  exact k

theorem coords {I : Type} [Fintype I] {f : ℝ → I → ℂ} {v : I → ℂ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (v i) z) :
    Moving f v z := by
  classical
  have expand (w : I → ℂ) : (∑ i, w i • axis i) = w := by
    funext j
    simp [sum_apply,axis,Pi.single_apply]
  have hs := sum univ (fun i t => f t i • axis i)
    (fun i => f z i • (0 : I → ℂ) + v i • axis i)
    (fun i _ => (fixed (axis i)).smul (h i))
  simpa only [smul_zero,zero_add,expand] using hs

#print axioms XuGap.Measured.Moving
#print axioms XuGap.Measured.Moving.fixed
#print axioms XuGap.Measured.Moving.add
#print axioms XuGap.Measured.Moving.sub
#print axioms XuGap.Measured.Moving.smul
#print axioms XuGap.Measured.Moving.sum
#print axioms XuGap.Measured.Moving.map
#print axioms XuGap.Measured.Moving.read
#print axioms XuGap.Measured.Moving.act
#print axioms XuGap.Measured.Moving.coords

end XuGap.Measured.Moving
