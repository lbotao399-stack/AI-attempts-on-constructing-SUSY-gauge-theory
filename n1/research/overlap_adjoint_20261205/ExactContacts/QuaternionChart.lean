import ExactContacts.RadialLink
import SphereChord
import XuGap.ActualU1GaugeContinuityU01
import LatticeGap.Fields

/-!
# A rational rotation of one fundamental link
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid

def row (q : Fin 4 → ℝ) : Mat2 :=
  let z := (q 0:ℂ) + (q 1:ℂ) * Complex.I
  let w := (q 2:ℂ) + (q 3:ℂ) * Complex.I
  !![z,w;-conj w,conj z]

def radiusSq (q : Fin 4 → ℝ) : ℝ := ∑ i, q i ^ 2

theorem row_matrix (u : SU2) : row (rowFour u) = fundamental u := by
  have h : (↑(rowFour u 0) + ↑(rowFour u 1)*Complex.I : ℂ) = fundamental u 0 0 :=
    Complex.re_add_im _
  have t : (↑(rowFour u 2) + ↑(rowFour u 3)*Complex.I : ℂ) = fundamental u 0 1 :=
    Complex.re_add_im _
  simp only [row,h,t,←Complex.star_def]
  exact (fundamental_form u).symm

theorem row_pair (q : Fin 4 → ℝ) : paired (row q) := ⟨rfl,rfl⟩

theorem row_det (q : Fin 4 → ℝ) : (row q).det = (radiusSq q : ℂ) := by
  rw [paired_value (row_pair q),radiusSq,Fin.sum_univ_four]
  apply congrArg (Complex.ofReal)
  rw [Complex.sq_norm,Complex.sq_norm]
  simp [row,Complex.normSq_apply]
  ring

def normalized (q : Fin 4 → ℝ) : Mat2 :=
  (radiusSq q : ℂ)⁻¹ • (row q * row q)

theorem row_special (q : Fin 4 → ℝ) (h : 0 < radiusSq q) :
    normalized q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have e : (normalized q).det = 1 := by
    rw [normalized,Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,row_det,
      ←pow_two,←mul_pow,inv_mul_cancel₀ (by exact_mod_cast h.ne'),one_pow]
  have a := paired_mul (row_pair q) (row_pair q)
  have b : paired (normalized q) := by
    simp [paired,normalized,a.1,a.2]
  have t : star (normalized q) = Matrix.adjugate (normalized q) := by
    rw [Matrix.star_eq_conjTranspose,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,b.1,b.2]
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr (by rw [t,Matrix.mul_adjugate,e,one_smul]),e⟩

def step (q : Fin 4 → ℝ) : SU2 :=
  if h : 0 < radiusSq q then ⟨⟨normalized q,(row_special q h).1⟩,(row_special q h).2⟩ else 1

theorem step_matrix (q : Fin 4 → ℝ) (h : 0 < radiusSq q) :
    fundamental (step q) = (radiusSq q : ℂ)⁻¹ • (row q * row q) := by
  rw [step,dif_pos h]; rfl

theorem step_row (u : SU2) : step (rowFour u) = u*u := by
  have e : radiusSq (rowFour u) = 1 := row_unit u
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental _ = fundamental _
  rw [step_matrix _ (by rw [e]; norm_num),e,row_matrix,Complex.ofReal_one,inv_one,one_smul,fund_mul]

end ExactContacts.Fluctuation
