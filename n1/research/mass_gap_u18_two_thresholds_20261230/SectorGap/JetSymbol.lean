import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Plane-wave coordinates for the original free-jet comparison

Use the upper right Weyl block in the U01 axis order. The scalar
product is bilinear, with no complex conjugation. The two Maxwell
polarizations isolate the two different excess spin degrees.
-/

noncomputable section
open Complex
namespace SectorGap.Jet

abbrev Spinor := Fin 2 → ℂ
abbrev Four := Fin 4 → ℂ
abbrev Block := Fin 2 → Fin 2 → ℂ

def weyl (p : Four) : Block :=
  ![![p 3 - I*p 2, -I*p 0 - p 1], ![-I*p 0 + p 1,p 3 + I*p 2]]

def invert (a : Block) : Four :=
  ![I*(a 0 1+a 1 0)/2, (a 1 0-a 0 1)/2, I*(a 0 0-a 1 1)/2, (a 0 0+a 1 1)/2]

theorem right_inverse (a : Block) : weyl (invert a) = a := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [weyl,invert] <;>
    ring_nf <;> simp [I_sq] <;> ring

theorem left_inverse (p : Four) : invert (weyl p) = p := by
  funext i
  fin_cases i <;> simp [invert,weyl] <;> ring_nf <;> simp [I_sq]

def momentum (u v : Spinor) : Four := invert fun a b => u a * v b

theorem at_momentum (u v : Spinor) (a b : Fin 2) :
    weyl (momentum u v) a b = u a * v b := by
  rw [momentum,right_inverse]

def dot (x y : Four) := ∑ i, x i * y i

theorem determinant (p : Four) :
    weyl p 0 0 * weyl p 1 1 - weyl p 0 1 * weyl p 1 0 = dot p p := by
  simp [weyl,dot,Fin.sum_univ_four]
  ring_nf
  simp [I_sq]
  ring

theorem null (u v : Spinor) : dot (momentum u v) (momentum u v) = 0 := by
  rw [← determinant]
  simp only [at_momentum]
  ring

theorem perp {p h : Four} (a : dot p p = 0) (b : dot h h = 0)
    (c : dot (p+h) (p+h) = 0) : dot p h = 0 := by
  have e : dot (p+h) (p+h) = dot p p + dot h h + 2 * dot p h := by
    simp [dot,Fin.sum_univ_four]
    ring
  rw [a,b,c,zero_add,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left two_ne_zero

theorem weyl_add (x y : Four) : weyl (x+y) = weyl x + weyl y := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [weyl] <;> ring

theorem perp_left (u v w : Spinor) : dot (momentum u v) (momentum u w) = 0 := by
  apply perp (null _ _) (null _ _)
  have add : momentum u v + momentum u w = momentum u (v+w) := by
    have inj : Function.Injective weyl := Function.LeftInverse.injective left_inverse
    apply inj
    rw [weyl_add]
    funext i j
    simp [mul_add,at_momentum]
  rw [add,null]

theorem perp_right (u v z : Spinor) : dot (momentum u v) (momentum z v) = 0 := by
  apply perp (null _ _) (null _ _)
  have add : momentum u v + momentum z v = momentum (u+z) v := by
    have inj : Function.Injective weyl := Function.LeftInverse.injective left_inverse
    apply inj
    rw [weyl_add]
    funext i j
    simp [add_mul,at_momentum]
  rw [add,null]

def form (p h : Four) (i j : Fin 4) := p i * h j - p j * h i

theorem maxwell {p h : Four} (a : dot p p = 0) (b : dot p h = 0) (j : Fin 4) :
    ∑ i, p i * form p h i j = 0 := by
  have e : ∑ i, p i * form p h i j = dot p p * h j - dot p h * p j := by
    rw [dot,dot,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold form
    ring
  simp [e,a,b]

theorem bianchi (p h : Four) (i j k : Fin 4) :
    p i * form p h j k + p j * form p h k i + p k * form p h i j = 0 := by
  unfold form
  ring

def spin (p h : Four) (a x b y : Fin 2) :=
  weyl p a x * weyl h b y - weyl p b y * weyl h a x

def coeff (a x : Fin 2) (i : Fin 4) := weyl (Pi.single i 1) a x

theorem expand (p : Four) (a x : Fin 2) :
    ∑ i, coeff a x i * p i = weyl p a x := by
  fin_cases a <;> fin_cases x <;>
    simp [coeff,weyl,Fin.sum_univ_four,Pi.single_apply] <;> ring

/-- The projection actually acts on the two-form components. -/
theorem spin_expand (p h : Four) (a x b y : Fin 2) :
    ∑ i, ∑ j, coeff a x i * coeff b y j * form p h i j = spin p h a x b y := by
  rw [spin,mul_comm (weyl p b y)]
  simp only [← expand,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold form
  ring

def L (p h : Four) (a b : Fin 2) :=
  (spin p h a 0 b 1 + spin p h b 0 a 1) / 2

def R (p h : Four) (a b : Fin 2) :=
  (spin p h 0 a 1 b + spin p h 0 b 1 a) / 2

theorem isolate_left (u v w : Spinor) (hv : v 0*w 1 - v 1*w 0 = 1) (a b : Fin 2) :
    L (momentum u v) (momentum u w) a b = u a*u b ∧
    R (momentum u v) (momentum u w) a b = 0 := by
  simp only [L,R,spin,at_momentum]
  constructor
  · calc
      _ = u a*u b*(v 0*w 1 - v 1*w 0) := by ring
      _ = _ := by rw [hv,mul_one]
  · ring

theorem isolate_right (u v z : Spinor) (hu : u 0*z 1 - u 1*z 0 = 1) (a b : Fin 2) :
    L (momentum u v) (momentum z v) a b = 0 ∧
    R (momentum u v) (momentum z v) a b = v a*v b := by
  simp only [L,R,spin,at_momentum]
  constructor
  · ring
  · calc
      _ = v a*v b*(u 0*z 1 - u 1*z 0) := by ring
      _ = _ := by rw [hu,mul_one]

end SectorGap.Jet

#print axioms SectorGap.Jet.right_inverse
#print axioms SectorGap.Jet.left_inverse
#print axioms SectorGap.Jet.at_momentum
#print axioms SectorGap.Jet.determinant
#print axioms SectorGap.Jet.null
#print axioms SectorGap.Jet.perp
#print axioms SectorGap.Jet.weyl_add
#print axioms SectorGap.Jet.perp_left
#print axioms SectorGap.Jet.perp_right
#print axioms SectorGap.Jet.maxwell
#print axioms SectorGap.Jet.bianchi
#print axioms SectorGap.Jet.expand
#print axioms SectorGap.Jet.spin_expand
#print axioms SectorGap.Jet.isolate_left
#print axioms SectorGap.Jet.isolate_right
