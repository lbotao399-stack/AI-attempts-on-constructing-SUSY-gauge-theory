import Transvection
import MagneticUncertainty

/-! The first difference of a Wilson shear knows its unchanged direction.
We do not need a small operator norm for that difference. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem gram_normal_step (G X : Op I) (s : star G = G) (sq : G*G = 1)
    (c : Commute G X) (h : X * star X = star X * X) :
    formGram (-(1/2:ℝ) • (X + star X) + G * ((1/2:ℝ) • (X - star X))) = formGram X := by
  let A := -(1/2:ℝ) • (X + star X)
  let B := (1/2:ℝ) • (X - star X)
  have e : star A = A := by simp [A,star_smul,star_add,add_comm]
  have f : star B = -B := by
    rw [show B = (1/2:ℝ) • (X - star X) from rfl,star_smul,star_trivial,star_sub,star_star,
      ← neg_sub X,smul_neg]
  have ca : Commute A G := by
    have p := c.star_star
    rw [s] at p
    exact ((c.add_right p).smul_right _).symm
  have ab : A*B = B*A := by
    simp only [A,B,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub,h]
    module
  change formGram (A+G*B) = _
  rw [formGram,star_add,star_mul,e,f,s,neg_mul,add_mul,mul_add,mul_add,neg_mul,neg_mul,
    ← mul_assoc A G,ca.eq,mul_assoc G,ab]
  have gb : Commute G B := by
    have p := c.star_star
    rw [s] at p
    exact (c.sub_right p).smul_right _
  rw [← mul_assoc _ G B,mul_assoc B G G,sq,mul_one,← mul_assoc G B,gb.eq]
  rw [← add_assoc,add_neg_cancel_right]
  simp only [A,B,formGram,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub,h]
  module

theorem gram_shear (U V : Op I) (u : U ∈ unitary (Op I)) (v : V ∈ unitary (Op I))
    (c : Commute U V) :
    formGram (U*V-V) = (2:ℝ) • (1-hermPart U) ∧
    (U*V-V)*star (U*V-V) = formGram (U*V-V) := by
  have p : U*V-V = V*(U-1) := by rw [c.eq,mul_sub,mul_one]
  have q : U*V-V = (U-1)*V := by rw [sub_mul,one_mul]
  have a : formGram (U*V-V) = (2:ℝ) • (1-hermPart U) := by
    rw [p,formGram_iso _ _ v.1,(formGram_unit _ u.1).2]
  refine ⟨a,?_⟩
  rw [a,q,star_mul,← mul_assoc,mul_assoc (U-1),v.2,mul_one]
  simp only [star_sub,star_one,sub_mul,mul_sub,one_mul,mul_one,u.2,hermPart]
  module

#print axioms gram_normal_step
#print axioms gram_shear
end Actual1655.EvenFlux
