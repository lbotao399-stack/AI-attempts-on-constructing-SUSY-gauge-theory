import XuGap.ActualU1WilsonFrameU01
import Mathlib.Tactic.Module

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualFreeSpinBand948
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01
noncomputable section
abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ

def vSq (v : Fin 4→ℝ) : ℝ := ∑ μ, (v μ)^2
def slashV (v : Fin 4→ℝ) : SpinMat := ∑ μ, (v μ:ℂ) • gammaSpin μ

theorem vSq_nonneg (v : Fin 4→ℝ) : 0≤vSq v := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem slash_star (v : Fin 4→ℝ) : star (slashV v)=slashV v := by
  unfold slashV
  simp [star_sum,star_smul,gamma_star]

theorem slash_anti (v : Fin 4→ℝ) : gradingSpin*slashV v=-(slashV v*gradingSpin) := by
  unfold slashV
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [grading_gamma,smul_neg]

theorem slash_sq (v : Fin 4→ℝ) : slashV v*slashV v=(vSq v:ℂ) • (1:SpinMat) := by
  unfold slashV vSq
  simp only [Fin.sum_univ_four,Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,gamma_sq]
  rw [gamma_cliff 1 0 (by decide),gamma_cliff 2 0 (by decide),gamma_cliff 3 0 (by decide),
    gamma_cliff 2 1 (by decide),gamma_cliff 3 1 (by decide),gamma_cliff 3 2 (by decide)]
  push_cast
  module

def bandK (v : Fin 4→ℝ) : SpinMat := gradingSpin*slashV v

theorem bandK_sq (v : Fin 4→ℝ) : bandK v*bandK v=-(vSq v:ℂ) • (1:SpinMat) := by
  unfold bandK
  calc
    _=(gradingSpin* (slashV v*gradingSpin))*slashV v := by noncomm_ring
    _= -((gradingSpin*gradingSpin)*(slashV v*slashV v)) := by
      rw [show slashV v*gradingSpin=-(gradingSpin*slashV v) by
        rw [slash_anti]; simp]
      noncomm_ring
    _=_ := by rw [grading_sq,Matrix.one_mul,slash_sq,neg_smul]

theorem bandK_anti (v : Fin 4→ℝ) : gradingSpin*bandK v+bandK v*gradingSpin=0 := by
  unfold bandK
  rw [← Matrix.mul_assoc,grading_sq,Matrix.one_mul,Matrix.mul_assoc,show
    slashV v*gradingSpin=-(gradingSpin*slashV v) by rw [slash_anti]; simp]
  rw [Matrix.mul_neg,← Matrix.mul_assoc,grading_sq,Matrix.one_mul,add_neg_cancel]

/-- Exact primary Bands(3) real spin involution W=2P−I.
The graph vector v is the actual real alias sum of the source;
no smallness of v, nor omission of principal alias, is needed here. -/
def freeSpinW (v : Fin 4→ℝ) : SpinMat :=
  ((1+vSq v:ℝ):ℂ)⁻¹ •
    (((1-vSq v:ℝ):ℂ) • gradingSpin + (2*Complex.I:ℂ) • bandK v)

theorem freeSpin_involution (v : Fin 4→ℝ) : freeSpinW v*freeSpinW v=1 := by
  have hn : ((1+vSq v:ℝ):ℂ)≠0 := by
    exact_mod_cast (by linarith [vSq_nonneg v] : (0:ℝ)<1+vSq v).ne'
  have hi : bandK v*gradingSpin=-(gradingSpin*bandK v) := by
    have h := bandK_anti v
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  unfold freeSpinW
  rw [smul_mul_smul_comm]
  have hN : ((((1-vSq v:ℝ):ℂ) • gradingSpin + (2*Complex.I:ℂ) • bandK v)*
      (((1-vSq v:ℝ):ℂ) • gradingSpin + (2*Complex.I:ℂ) • bandK v)) =
      (((1+vSq v:ℝ):ℂ)^2) • (1:SpinMat) := by
    simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,grading_sq,hi,bandK_sq,smul_smul]
    push_cast
    match_scalars
    all_goals ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring
  rw [hN,smul_smul,pow_two]
  have he : ((↑(1+vSq v):ℂ)⁻¹* ((↑(1+vSq v):ℂ)⁻¹))*((↑(1+vSq v):ℂ)*(↑(1+vSq v):ℂ))=1 := by
    calc
      _ = (↑(1+vSq v):ℂ)⁻¹ * ↑(1+vSq v) * ((↑(1+vSq v):ℂ)⁻¹ * ↑(1+vSq v)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hn, one_mul]
  rw [he,one_smul]

theorem bandK_star (v : Fin 4→ℝ) : star (bandK v)=-(bandK v) := by
  rw [bandK,star_mul,grading_star,slash_star,slash_anti]
  simp

theorem freeSpin_hermitian (v : Fin 4→ℝ) : star (freeSpinW v)=freeSpinW v := by
  unfold freeSpinW
  simp [star_smul,star_add,grading_star,bandK_star,Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,neg_smul,smul_neg]

end
end XuGap.OriginalActualFreeSpinBand948
#print axioms XuGap.OriginalActualFreeSpinBand948.slash_sq
#print axioms XuGap.OriginalActualFreeSpinBand948.freeSpin_involution
#print axioms XuGap.OriginalActualFreeSpinBand948.freeSpin_hermitian
