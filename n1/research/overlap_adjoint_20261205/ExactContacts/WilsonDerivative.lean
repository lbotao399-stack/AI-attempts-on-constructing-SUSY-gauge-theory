import ExactContacts.ThermalMean

/-!
# Differentiating a real insertion against the actual coupling
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb

theorem weight_exp (P : Bool) (x : ℝ) (U : Config n) :
    weight P x U = Real.exp (x*(6*(n:ℝ)^4-deficit P U)) * weight P 0 U := by
  have e := weight_shift P x x U
  rw [sub_self,←Real.exp_nat_mul] at e
  rw [mul_sub,Real.exp_sub,div_mul_eq_mul_div,eq_div_iff (Real.exp_pos _).ne',mul_comm (weight P x U)]
  push_cast at e
  rw [mul_comm x (6*(n:ℝ)^4)]
  exact e

theorem weight_hasDeriv (P : Bool) (β : ℝ) (U : Config n) :
    HasDerivAt (fun x => weight P x U)
      ((6*(n:ℝ)^4-deficit P U) * weight P β U) β := by
  have f := (((hasDerivAt_id' β).mul_const (6*(n:ℝ)^4-deficit P U)).exp).mul_const
    (weight P 0 U)
  simp only [one_mul] at f
  simp_rw [weight_exp P β,funext fun x => weight_exp P x U]
  exact f.congr_deriv (by ring)

theorem joint (b : Geometry) (P : Bool) :
    Continuous (fun x : ℝ × Config b.n => weight P x.1 x.2) := by
  have h := ((continuous_fst.mul ((continuous_const (y:=6*(b.n:ℝ)^4)).sub
    ((deficit_continuous (n:=b.n) P).comp continuous_snd))).rexp).mul
    ((weight_continuous b P 0).comp continuous_snd)
  exact h.congr fun x => (weight_exp P x.1 x.2).symm

end ExactContacts.Curvature
