import MatchingLines

/-! Exact phase dependence and common nearest-root estimates for the two
possible directions of magnetic translation. The AP seams stay fixed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem offset_character (l : Label) (α : Axis → ℝ) (hn : N.val = 20)
    (x : Site N) (i : Axis) :
    cartanPhase (angle l α (x,i)) (0,0) =
    Complex.exp (-(α i:ℂ)/20*Complex.I) * cartanPhase (angle l 0 (x,i)) (0,0) := by
  have a : angle l α (x,i) = α i/40 + angle l 0 (x,i) := by
    simp [angle,hn]
    ring
  rw [a,cartan_phase_add]
  congr 1
  simp [cartanPhase]
  congr 1
  ring

theorem oriented_offset (m : Matching) (α : Axis → ℝ) (hn : N.val = 20) (i : Axis) :
    (oriented N m α).T i = Complex.exp (-(α (axesOrder m i):ℂ)/20*Complex.I) •
      (oriented N m 0).T i := by
  let R := MonoidHom.id (UNI (Fin 1))
  let U := fun δ => lineLinks (N:=N) (angle (pairedLabel m) δ) (0,0)
  let j := axesOrder m i
  change shift R (U α) (anticut N) j =
    Complex.exp (-(α j:ℂ)/20*Complex.I) • shift R (U 0) (anticut N) j
  rw [shift,shift,← jump_smul]
  congr 1
  funext x
  simp only [hop,color,R,MonoidHom.id_apply,U,lineLinks,lineLink,Pi.smul_apply,
    op_kron_smul,offset_character _ α hn,mul_smul]
  rw [smul_comm]

theorem oriented_selector (N : Side) (m : Matching) (α : Axis → ℝ) :
    spinSelector (oriented N m α) = spinSelector (oriented N m 0) := rfl

theorem phaseQ_cycle : phaseQ ^ (400 : ℤ) = 1 := by
  rw [phaseQ,← Complex.exp_int_mul,formTheta]
  convert Complex.exp_int_mul_two_pi_mul_I (-1) using 2
  push_cast
  ring

theorem phaseQ_nat (k : ℤ) : ∃ n : ℕ, phaseQ ^ n = phaseQ ^ k := by
  have nz : phaseQ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨(k % 400).toNat,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (400 : ℤ) ≠ 0))]
  calc
    _ = phaseQ ^ (k % 400 + 400 * (k / 400)) := by
      rw [zpow_add₀ nz,zpow_mul,phaseQ_cycle,one_zpow,mul_one]
    _ = _ := by rw [Int.emod_add_mul_ediv]

theorem phaseQ_round (x : ℝ) :
    ∃ k : ℤ, ‖Complex.exp (-(x:ℂ)/20*Complex.I) - phaseQ ^ k‖ ≤ 8/1000 := by
  let k := round (x/20/formTheta)
  have pos : 0 < formTheta := by linarith [formTheta_bounds.1]
  have small : |x/20 - k*formTheta| ≤ 8/1000 := by
    have h' := mul_le_mul_of_nonneg_right (abs_sub_round (x/20/formTheta)) pos.le
    have e : |x/20/formTheta - (k:ℝ)| * formTheta = |x/20 - k*formTheta| := by
      rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    exact e.symm.trans_le (h'.trans (by linarith [formTheta_bounds.2]))
  let d := (x/20-k*formTheta)/2
  have rel : Complex.exp (-(x:ℂ)/20*Complex.I) = cartanPhase d (0,0) * phaseQ ^ k := by
    rw [phaseQ,← Complex.exp_int_mul]
    simp [cartanPhase,d,← Complex.exp_add]
    congr 1
    ring
  have q : ‖phaseQ ^ k‖ = 1 := by
    rw [norm_zpow,phaseQ,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_zpow]
  refine ⟨k,?_⟩
  rw [rel,← sub_one_mul,norm_mul,q,mul_one]
  apply (cartan_phase_chord _ _).trans
  unfold d
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith

theorem phase_near (x : ℝ) :
    ∃ a b : ℕ, ‖Complex.exp (-(x:ℂ)/20*Complex.I) - phaseQ ^ a‖ ≤ 8/1000 ∧
      ‖Complex.exp (-(x:ℂ)/20*Complex.I) - (star phaseQ) ^ b‖ ≤ 8/1000 := by
  obtain ⟨k,bound⟩ := phaseQ_round x
  obtain ⟨a,ha⟩ := phaseQ_nat k
  obtain ⟨b,hb⟩ := phaseQ_nat (-k)
  refine ⟨a,b,ha.symm ▸ bound,?_⟩
  rw [← inv_eq_of_mul_eq_one_left phase_unit,inv_pow,hb,zpow_neg,inv_inv]
  exact bound

#print axioms offset_character
#print axioms oriented_offset
#print axioms oriented_selector
#print axioms phaseQ_cycle
#print axioms phaseQ_nat
#print axioms phaseQ_round
#print axioms phase_near
end Actual1655.EvenFlux
