import ChargeLimit.ModeChiral
import ChargeLimit.ModeProbe

/-! The minimizing clover really is alternating in the exact two-link channel. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

def color (F : Adapter.Colors) (a : Fin 3) : Form := fun i j => F i j a

theorem contraction (F : Adapter.Colors) (a : Fin 3) (s b : Fin 4) :
    Adapter.contracted F s b a * (1/2:ℂ) = gammaForm (color F a) s b := by
  simp only [Adapter.contracted,gammaForm,color,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,mul_comm (1/2:ℂ)]

theorem alternating (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    Channel.Alternates (color (Tree.field A x) a) := by
  obtain ⟨D,_,hd⟩ := Whitney.attained (A a)
  intro i j
  simp only [color,Tree.field,← hd,Tree.sample,Whitney.skew D i j,Pi.neg_apply,
    Finset.sum_neg_distrib,mul_neg,Complex.ofReal_neg]
  rw [Finset.sum_comm]
  simp only [Tree.start,sub_right_comm]

end ChargeLimit.Dispersion
