import ChargeLimit.ModeLimit
import ChargeLimit.ChannelPivot
import ChargeLimit.ChannelWedge

/-! The opposite chiral projection keeps precisely the odd part, in the centered Dirac channel. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

open Cube (proj proj_square proj_slide proj_even)
open Channel (Form gammaForm Covector)

def gradient (p : Momentum) : Covector := fun i => Complex.I * p i

lemma gamma_comm (c : Bool) (F : Form) :
    proj c * gammaForm F = gammaForm F * proj c := by
  simp only [gammaForm,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,proj_even]

lemma slash_slide (c : Bool) (p : Momentum) :
    proj c * slash p = slash p * proj (!c) := by
  simp only [slash,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,proj_slide]

lemma keep_odd (c : Bool) (p : Momentum) :
    proj c * slash p * proj (!c) = proj c * slash p := by
  rw [slash_slide,Matrix.mul_assoc,proj_square]

lemma projection (c : Bool) (F : Form) (z : Phase) :
    proj c * (gammaForm F * symbol z) * proj (!c) =
      proj c * gammaForm F * Channel.slash (gradient (vector z)) := by
  change _ = proj c * gammaForm F * slash (vector z)
  rw [← Matrix.mul_assoc,gamma_comm,Matrix.mul_assoc (gammaForm F) (proj c),
    Matrix.mul_assoc (gammaForm F),split,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,Channel.proj_orthogonal,smul_zero,
    zero_add,keep_odd,Matrix.mul_assoc]

theorem channel (c : Bool) {F : Form} (hf : Channel.Alternates F) (z : Phase) :
    proj c * (gammaForm F * symbol z) * proj (!c) =
      Channel.applyTo (Channel.classical c) (Channel.tensor (gradient (vector z)) F) := by
  rw [projection,Channel.fermion_matrix c hf]

theorem channel_limit (c : Bool) (F : Form) (l : Fin 4 → ℤ) :
    Tendsto (fun N : ℕ+ => (N.val : ℝ) •
      (proj c * (gammaForm F * symbol (phase (angle N l))) * proj (!c)))
        atTop (𝓝 (proj c * gammaForm F * Channel.slash (gradient (level l)))) := by
  have he := ((discrete l).const_mul (gammaForm F)).const_mul (proj c)
  have h := he.mul_const (proj (!c))
  have hs : proj c * (gammaForm F * slash (level l)) * proj (!c) =
      proj c * gammaForm F * slash (level l) := by
    rw [← Matrix.mul_assoc,gamma_comm,Matrix.mul_assoc (gammaForm F) (proj c),
      Matrix.mul_assoc (gammaForm F),keep_odd]
  rw [hs] at h
  simpa only [Matrix.mul_smul,Matrix.smul_mul] using! h

end ChargeLimit.Dispersion
