import ChargeLimit.APSpin

/-! Diagonalization of the literal Wilson, overlap and chiral factors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}

def h (z : Phase) := gammaFive * Dispersion.block z
def v (z : Phase) := (Dispersion.radius z)⁻¹ • Dispersion.block z
def d (z : Phase) := (1/2:ℝ) • symbol z

lemma h_diag (cut : Lattice N) :
    Diagonal cut (H cut) (fun q => spin (h (frequency q))) := by
  apply from_spin
  intro q u
  by_cases hn : (fourier cut).col (q,u) = 0
  · rw [hn,Matrix.mulVec_zero,Matrix.mulVec_zero]
  exact (Propagator.column cut (q,u)).hermitian hn

lemma d_diag (cut : Lattice N) :
    Diagonal cut (D cut) (fun q => spin (d (frequency q))) := by
  apply from_spin
  intro q u
  rw [d,Dispersion.spin_scale,Matrix.smul_mulVec,← (Propagator.column cut (q,u)).action,
    smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
  rfl

lemma v_diag (cut : Lattice N) :
    Diagonal cut (V cut) (fun q => spin (v (frequency q))) := by
  intro p q
  rw [V,unit,s_sub,s_scale,s_one,d_diag cut p q]
  have he : prod (1:Spin) (1:Color) = 1 := spin_one
  by_cases heq : p = q
  · simp only [heq,if_true,d,spin,prod_scale,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,
      one_smul,symbol,prod_add,he,add_sub_cancel_left,v]
  simp [heq]

end ChargeLimit.Screening
