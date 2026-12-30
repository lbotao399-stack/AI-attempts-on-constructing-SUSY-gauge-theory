import KineticBound

/-! Reassemble the two spin planes on the physical magnetic line. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I)

theorem kinetic_cross
    (h02 : W.T 0 * W.T 2 = W.T 2 * W.T 0) (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1) (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    kineticPair W 0 1 * kineticPair W 2 3 + kineticPair W 2 3 * kineticPair W 0 1 = 0 := by
  have f := kinetic_commuting W 0 2 (by decide) h02
  have g := kinetic_commuting W 0 3 (by decide) h03
  have h := kinetic_commuting W 1 2 (by decide) h12
  have i := kinetic_commuting W 1 3 (by decide) h13
  simp only [kineticPair,add_mul,mul_add]
  rw [eq_neg_of_add_eq_zero_left f,eq_neg_of_add_eq_zero_left g,
    eq_neg_of_add_eq_zero_left h,eq_neg_of_add_eq_zero_left i]
  abel

theorem two_squares (μ : ℝ)
    (cross : kineticPair W 0 1 * kineticPair W 2 3 + kineticPair W 2 3 * kineticPair W 0 1 = 0) :
    let X := lapPair W 0 1 + lapPair W 2 3 - (2*μ) • (1:Op I)
    let A := kineticPair W 0 1
    let B := kineticPair W 2 3
    shiftedSquare W (1-2*μ) = (2:ℝ) • (X*X + (-(A*A) + -(B*B))) := by
  intro X A B
  have decomp : W.H0 + (1-2*μ) • (1:Op I) = X + (A+B) := by
    unfold X A B kineticPair kinetic lapPair
    rw [WilsonFrame.H0,Fin.sum_univ_four]
    simp only [WilsonFrame.inc]
    module
  have sx : star X = X := by
    simp only [X,lapPair,star_add,star_sub,star_smul,star_trivial,star_one,
      (W.lap_sa _).star_eq]
  have sk : star (A+B) = -(A+B) := by
    simp only [A,B,kineticPair,star_add,kinetic_star,neg_add]
  have co : A*B + B*A = 0 := cross
  rw [shiftedSquare,decomp,star_add,sx,sk]
  simp only [add_mul,mul_add,mul_neg,neg_mul,eq_neg_of_add_eq_zero_left co]
  module

def PlaneVector (θ μ : ℝ) (v : I → ℂ) : Prop :=
  μ ≤ θ/2 - θ^2/64 ∧ 0 < (star v ⬝ᵥ v).re ∧
  lapPair W 0 1 *ᵥ v = μ • v ∧ lapPair W 2 3 *ᵥ v = μ • v ∧
  planeJ W 0 1 *ᵥ v = -v ∧ planeJ W 2 3 *ᵥ v = -v

theorem matching_trial {N : Side} (m : Matching) (hn : 20 ≤ N.val)
    (μ : ℝ) (v : LineSite N → ℂ)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v) :
    ScaleTrial (fluxAngle N) (oriented N m 0) (1-2*μ) v := by
  obtain ⟨_,a,b,c,d,e,f⟩ := paired_table m
  obtain ⟨g,n,l,r,j,k⟩ := seed
  have p := angle_pos N
  have q := angle_small hn
  let F := oriented N m 0
  have x := kinetic_trial F _ μ p q g 0 1 (by decide) (pair_at N m 0 0 1 a) v j l
  have y := kinetic_trial F _ μ p q g 2 3 (by decide) (pair_at N m 0 2 3 b) v k r
  have h := kinetic_cross F (oriented_cross m 0 N 0 2 c) (oriented_cross m 0 N 0 3 d)
    (oriented_cross m 0 N 1 2 e) (oriented_cross m 0 N 1 3 f)
  let Z := lapPair F 0 1 + lapPair F 2 3 - (2*μ) • (1:Op (LineSite N))
  have z : Z *ᵥ v = 0 := by
    unfold Z F
    rw [Matrix.sub_mulVec,Matrix.add_mulVec,l,r,Matrix.smul_mulVec,Matrix.one_mulVec,
      mul_smul,two_smul,sub_self]
  have t : tested (Z*Z) v = 0 := by
    rw [tested,← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re]
  refine ⟨by nlinarith,n,?_⟩
  have s := two_squares F μ h
  dsimp only at s
  rw [s,tested_smul,tested_add,tested_add,t]
  linarith [mul_nonneg (sq_nonneg (fluxAngle N)) n.le]

#print axioms kinetic_cross
#print axioms two_squares
#print axioms matching_trial
end Actual1655.EvenFlux
