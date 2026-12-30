import MatchingGap

/-! Excluding positive chirality below an energy threshold forces every
subthreshold eigenvector of the safe half-overlap energy into the kernel.
No multiplicity or index hypothesis is imposed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

open scoped ComplexOrder in
theorem companion_negative (G S : Op I) (gg : G*G = 1) (sg : S*G = G*S)
    (t r : ℝ) (lt : r < t)
    (plus : ∀ w, G *ᵥ w = w → t * (star w ⬝ᵥ w).re ≤ tested S w)
    (x : I → ℂ) (xe : S *ᵥ x = (r:ℂ) • x) :
    G *ᵥ x = -x := by
  let y := x + G *ᵥ x
  have gy : G *ᵥ y = y := by
    rw [show y = x + G *ᵥ x from rfl,Matrix.mulVec_add,Matrix.mulVec_mulVec,gg,Matrix.one_mulVec,add_comm]
  have sy : S *ᵥ y = (r:ℂ) • y := by
    unfold y
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,sg,← Matrix.mulVec_mulVec,xe,
      Matrix.mulVec_smul,smul_add]
  apply eq_neg_of_add_eq_zero_right
  change y = 0
  by_contra ne
  have pos : 0 < (star y ⬝ᵥ y).re := (Complex.pos_iff.mp
    (lt_of_le_of_ne (dotProduct_star_self_nonneg y)
      (Ne.symm (mt dotProduct_star_self_eq_zero.mp ne)))).1
  have q := plus y gy
  rw [tested,sy,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul] at q
  exact (mul_lt_mul_of_pos_right lt pos).not_ge q

theorem companion_zero [Nonempty I] (W : WilsonFrame I) (safe : Safe W.H)
    (t : ℝ) (hi : t ≤ 1)
    (plus : ∀ w, W.chir *ᵥ w = w → t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w)
    (r : ℝ) (lt : r < t) (x : I → ℂ) (xe : ovEnergy W *ᵥ x = (r:ℂ) • x) :
    W.overlap *ᵥ x = 0 := by
  let D := W.overlap
  let G := W.chir
  let S := ovEnergy W
  have normal : star D * D = D * star D := frame_normal W safe
  have g1 : D * G = G * star D := gamma_star W safe
  have g2 : G * D = star D * G := star_gamma W safe
  have sg : S * G = G * S := by
    rw [show S = star D * D from rfl,mul_assoc,g1,← mul_assoc,← g2,mul_assoc,← normal]
  have sd : S * D = D * S := by
    rw [show S = star D * D from rfl,← mul_assoc D,← normal]
  have eigen : S *ᵥ x = (r:ℂ) • x := xe
  have neg := companion_negative G S W.chirSq sg t r lt plus
  have gx := neg x eigen
  have gd := neg (D *ᵥ x) (by
    rw [Matrix.mulVec_mulVec,sd,← Matrix.mulVec_mulVec,eigen,Matrix.mulVec_smul])
  rw [Matrix.mulVec_mulVec,g2,← Matrix.mulVec_mulVec,gx,Matrix.mulVec_neg] at gd
  have same : star D *ᵥ x = D *ᵥ x := neg_injective gd
  have gw : D + star D = S + S := by
    rw [show S = star D * D from rfl,normal]
    exact gw_circle W safe
  have twice := congrArg (fun A : Op I => A *ᵥ x) gw
  rw [Matrix.add_mulVec,Matrix.add_mulVec,same,eigen,← two_smul ℂ,← two_smul ℂ] at twice
  have act : D *ᵥ x = (r:ℂ) • x :=
    (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)) twice
  have e : (r:ℂ) • (D *ᵥ x) = D *ᵥ x := by
    calc
      _ = star D *ᵥ (D *ᵥ x) := by rw [act,Matrix.mulVec_smul,same,act]
      _ = _ := by rw [Matrix.mulVec_mulVec]; exact eigen.trans act.symm
  have z : ((r:ℂ)-1) • (D *ᵥ x) = 0 := by rw [sub_smul,e,one_smul,sub_self]
  exact (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (lt.trans_le hi).ne))

#print axioms companion_negative
#print axioms companion_zero
end Actual1655.EvenFlux
