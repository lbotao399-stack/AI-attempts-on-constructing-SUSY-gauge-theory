import JetModes
import Polar
import Energy
import JetGram

/-! The first correction of a normalized kernel column is proportional to Z.
Here the polar root is evaluated only on the unperturbed two-wave space. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def rootAt (N : Side) (l : Label) := polarR (rotated axes (curve N l 0))
def gain (r w : ℝ) : ℝ := ((1+r)*(r+w))⁻¹
def velocity (N : Side) (l : Label) :=
  gain (cutR N (blockL l)) (cutW N (blockL l)) • jetZ N l

theorem radius_pos (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) : 0 < cutR N (blockL l) := by
  have hs := cut_sin_pos N hn
  have size := (cut_spec l exc).1
  have count : 0 < (blockL l).card := by omega
  unfold cutR
  positivity

theorem root_modes (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) :
    rootAt N l * jetY N l = cutR N (blockL l) • jetY N l ∧
    rootAt N l * jetZ N l = cutR N (blockL l) • jetZ N l := by
  have safe := (polarR_curve_safe N l).self_of_nhds
  have e : (rotated axes (curve N l 0)).H ^ 2 = star (jetA N l 0) * jetA N l 0 :=
    (polarR_sqH _ safe).symm.trans (polarR_sq _ safe)
  have p := radius_pos N l hn exc
  constructor
  · apply polarR_action _ safe _ _ p
    rw [e,Matrix.mul_assoc,flat_AY,Matrix.mul_add,Matrix.mul_smul,flat_star_AY,flat_star_AZ]
    module
  apply polarR_action _ safe _ _ p
  rw [e,Matrix.mul_assoc,flat_AZ,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    flat_star_AZ,flat_star_AY]
  module

variable {I : Type} [Fintype I] [DecidableEq I]
theorem velocity_eq (A R : Op I) (Y Z : Matrix I SpinIdx ℂ) (r w : ℝ)
    (hr : 0 < r) (hp : 0 < r+w)
    (ry : R * Y = r • Y) (rz : R * Z = r • Z)
    (ay : star A * Y = w • Y - Z)
    (az : star A * Z = w • Z + (r^2-w^2) • Y)
    (a : A * Z = w • Z - (r^2-w^2) • Y) :
    tangential A R * (gain r w • Z) = -(R * (-Y) + star A * Y) := by
  have val : tangential A R * Z = ((1+r)*(r+w)) • ((r-w) • Y + Z) := by
    rw [tangential,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.add_mul,
      Matrix.add_mul,Matrix.one_mul,az,a,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      ry,rz,ay,az]
    module
  rw [Matrix.mul_smul,val,gain,inv_smul_smul₀ (mul_pos (by positivity) hp).ne',
    Matrix.mul_neg,ry,ay]
  module

theorem actual_velocity (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) :
    tangential (jetA N l 0) (rootAt N l) * velocity N l =
      -(rootAt N l * (-jetY N l) + star (jetA N l 0) * jetY N l) := by
  have sz := (cut_spec l exc).1
  have hp := cut_rw_pos N (blockL l) hn (Finset.card_pos.mp (by omega))
  obtain ⟨ry,rz⟩ := root_modes N l hn exc
  exact velocity_eq _ _ _ _ _ _ (radius_pos N l hn exc) hp ry rz
    (flat_star_AY _ _) (flat_star_AZ _ _) (flat_AZ _ _)

omit [DecidableEq I] in
theorem skew_value (A : Op I) (Y Z : Matrix I SpinIdx ℂ) (H : Op SpinIdx)
    (r w c : ℝ) (az : A * Z = w • Z - (r^2-w^2) • Y)
    (bz : star A * Z = w • Z + (r^2-w^2) • Y)
    (yz : Yᴴ * Z = -H) (hh : star H = -H) :
    skewTest A (Y - -Y) (c • Z) = (4*c - 2*(r^2-w^2)*c^2) • H := by
  have zy : Zᴴ * Y = H := by
    have t := congrArg Matrix.conjTranspose yz
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_neg,← Matrix.star_eq_conjTranspose,hh,neg_neg] at t
  have e : (A - star A) * Z = (-2*(r^2-w^2)) • Y := by
    rw [Matrix.sub_mul,az,bz]
    module
  rw [skewTest,Matrix.mul_smul,e,Matrix.conjTranspose_smul,star_trivial,sub_neg_eq_add,
    Matrix.conjTranspose_add,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,zy,yz]
  module

theorem spin_skew (N : Side) (l : Label) (exc : exceptional l = true) :
    star (cutG N (blockL l) * gammaOp (axisA l) * gammaOp (axisB l)) =
      -(cutG N (blockL l) * gammaOp (axisA l) * gammaOp (axisB l)) := by
  obtain ⟨_,ha,hb,ne,_⟩ := cut_spec l exc
  rw [star_mul,star_mul,cutG_star,(gammaAdj _).star_eq,(gammaAdj _).star_eq,
    cutG_swap _ _ _ ha,mul_neg,← mul_assoc,cutG_swap _ _ _ hb,neg_mul,neg_neg,
    mul_assoc,gammaSwap _ _ ne.symm,mul_neg,← mul_assoc]

theorem coefficient (r w : ℝ) (hr : 0 < r) (hp : 0 < r+w) :
    4 * gain r w - 2*(r^2-w^2)*gain r w^2 =
    4 * ((1 + 2/(r+w))/(2*(1+r)^2)) := by
  have hn : 0 < 1+r := by positivity
  unfold gain
  field_simp
  ring

theorem actual_skew (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) :
    skewTest (jetA N l 0) (jetY N l - -jetY N l) (velocity N l) =
      (4:ℂ) • cutS2 N (blockL l) (axisA l) (axisB l) := by
  have sz := (cut_spec l exc).1
  have hp := cut_rw_pos N (blockL l) hn (Finset.card_pos.mp (by omega))
  rw [velocity,skew_value _ _ _ _ _ _ _ (flat_AZ N l) (flat_star_AZ N l)
    (cross_gram N l exc) (spin_skew N l exc),coefficient _ _ (radius_pos N l hn exc) hp,
    cutS2,cutFactor,← smul_smul]
  norm_cast

theorem velocity_perp (N : Side) (l : Label) (exc : exceptional l = true) :
    (cutBasis N l)ᴴ * velocity N l = 0 := by
  rw [velocity,Matrix.mul_smul,perpendicular _ _ exc,smul_zero]

#print axioms radius_pos
#print axioms root_modes
#print axioms velocity_eq
#print axioms actual_velocity
#print axioms skew_value
#print axioms spin_skew
#print axioms coefficient
#print axioms actual_skew
#print axioms velocity_perp
end Actual1655.EvenFlux
