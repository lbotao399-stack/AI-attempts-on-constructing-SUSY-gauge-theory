import MatchingSquare
import UniformTrial

/-! The skew Wilson term on a magnetic plane. The spin sign enters
through the rightmost J, so a negative spin eigenvector suffices. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] (W : WilsonFrame I)

def kinetic (i : Axis) := W.gamma i * W.diff i
def kineticPair (i j : Axis) := kinetic W i + kinetic W j
def lapPair (i j : Axis) := W.lap i + W.lap j
def diagSq (i j : Axis) := W.lap i * W.lap i + W.lap j * W.lap j

theorem kinetic_star (i : Axis) : star (kinetic W i) = - kinetic W i := by
  rw [kinetic,star_mul,(W.gammaSA i).star_eq,W.diff_skew,neg_mul,(W.spin_diff i i).symm.eq]

theorem kinetic_mul (i j : Axis) :
    kinetic W i * kinetic W j = W.diff i * W.diff j * (W.gamma i * W.gamma j) := by
  rw [kinetic,kinetic,(W.spin_diff i i).eq,(W.spin_diff j j).eq,mul_assoc,
    ← mul_assoc (W.gamma i), (W.spin_diff i j).eq,mul_assoc,mul_assoc]

theorem kinetic_mix (i j : Axis) (ne : i ≠ j) :
    kinetic W i * kinetic W j + kinetic W j * kinetic W i =
      (W.diff i * W.diff j - W.diff j * W.diff i) * (W.gamma i * W.gamma j) := by
  rw [kinetic_mul,kinetic_mul,W.cliff j i ne.symm,mul_neg,sub_mul,sub_eq_add_neg]

theorem kinetic_commuting (i j : Axis) (ne : i ≠ j)
    (h : W.T i * W.T j = W.T j * W.T i) :
    kinetic W i * kinetic W j + kinetic W j * kinetic W i = 0 := by
  have ad (i j : Axis) (he : W.T i * W.T j = W.T j * W.T i) :
      Commute (star (W.T i)) (W.T j) := by
    have t := congrArg (fun X => star (W.T i) * X * star (W.T i)) he
    rw [← mul_assoc,(W.shiftU i).1,one_mul,mul_assoc,mul_assoc,
      (W.shiftU i).2,mul_one] at t
    exact t.symm
  have s : Commute (W.T i) (W.T j) := h
  have p : Commute (W.diff i) (W.diff j) := by
    unfold WilsonFrame.diff
    exact (((s.sub_right (ad _ _ h.symm).symm).sub_left
      ((ad _ _ h).sub_right s.star_star)).smul_left _).smul_right _
  rw [kinetic_mix W i j ne,p.eq,sub_self,zero_mul]

theorem kinetic_identity (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (i j : Axis) (ne : i ≠ j) (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    let C := fun k => 1-W.lap k
    let L := lapPair W i j;
    -(kineticPair W i j * kineticPair W i j) = (2:ℝ) • L - diagSq W i j +
      thetaTan θ • ((C i * C j + C j * C i) * planeJ W i j) := by
  have e := (theta_spin_rules θ hp hu W i j hw).2.2
  dsimp only
  have k (a : Axis) : kinetic W a * kinetic W a =
      W.lap a * W.lap a - (W.lap a + W.lap a) := by
    rw [kinetic_mul,W.gammaSq,mul_one,← W.lap_diff_sq a]
    abel
  rw [kineticPair,add_mul,mul_add,mul_add,add_assoc,← add_assoc (kinetic W i * kinetic W j),
    kinetic_mix _ _ _ ne,k,k,e,thetaZ,Matrix.smul_mul,neg_mul,neg_smul,mul_smul,
    Complex.coe_smul,planeJ,Matrix.mul_smul,diagSq,lapPair]
  module

#print axioms kinetic_star
#print axioms kinetic_mul
#print axioms kinetic_mix
#print axioms kinetic_commuting
#print axioms kinetic_identity
end Actual1655.EvenFlux
