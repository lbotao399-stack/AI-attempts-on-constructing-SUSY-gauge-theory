import ChargeLimit.ModeChiral

/-! A common actual centered product test for any alternating curvature and prescribed divergence. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

open Channel (Tensor bare affine potential Hessian fermion gauge)

def chooseH (g : Covector) : Tensor ℂ :=
  fun i j s => if i = j then (1/3:ℂ) * g s else 0

lemma hessian (g : Covector) : Hessian (chooseH g) := by
  intro i j s
  simp [chooseH,eq_comm]

lemma source (g : Covector) : Channel.divergence (Channel.curl (chooseH g)) = g := by
  funext s
  simp [Channel.divergence,Channel.curl,chooseH,Finset.sum_sub_distrib]
  ring

def reading (c : Bool) (t : ℂ) (r : Channel.Read) (z : Phase) (F : Form) (g : Covector) :=
  bare t c r (affine 1 0) (affine 1 (gradient (vector z))) (potential F (chooseH g))

variable {F : Form} {t : ℂ}

theorem spin_reading (c : Bool) (ht : t ≠ 0) (hf : Channel.Alternates F)
    (z : Phase) (g : Covector) :
    proj c * (gammaForm F * symbol z) * proj (!c) = reading c t fermion z F g := by
  rw [reading,Channel.dirac c ht _ _ _ _ hf (hessian g),one_smul,projection]

lemma slide (c : Bool) (g : Covector) :
    proj c * Channel.slash g = Channel.slash g * proj (!c) := by
  simp only [Channel.slash,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,proj_slide]

theorem gauge_reading (c : Bool) (ht : t ≠ 0) (hf : Channel.Alternates F)
    (z : Phase) (g : Covector) :
    proj c * Channel.slash g * proj (!c) = reading c t gauge z F g := by
  rw [reading,Channel.maxwell c ht _ _ _ _ hf (hessian g),one_mul,one_smul,source,
    slide,Matrix.mul_assoc,proj_square]

end ChargeLimit.Dispersion
