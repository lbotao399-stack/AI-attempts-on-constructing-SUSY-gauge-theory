import MatchingSquare

/-! Exact centering at general clock size, with no continuity assumption
on the chosen magnetic translation. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem angle_character (l : Label) (α : Axis → ℝ)
    (x : Site N) (i : Axis) :
    cartanPhase (angle l α (x,i)) (0,0) =
    Complex.exp (-(α i:ℂ)/N.val*Complex.I) * cartanPhase (angle l 0 (x,i)) (0,0) := by
  have a : angle l α (x,i) = α i/(2*N.val) + angle l 0 (x,i) := by
    simp [angle]
    ring
  rw [a,cartan_phase_add]
  congr 1
  simp [cartanPhase]
  congr 1
  have h : (N.val:ℂ) ≠ 0 := by exact_mod_cast (nPos N).ne'
  field_simp

theorem angle_offset (m : Matching) (α : Axis → ℝ) (i : Axis) :
    (oriented N m α).T i = Complex.exp (-(α (axesOrder m i):ℂ)/N.val*Complex.I) •
      (oriented N m 0).T i := by
  let R := MonoidHom.id (UNI (Fin 1))
  let U := fun δ => lineLinks (N:=N) (angle (pairedLabel m) δ) (0,0)
  let j := axesOrder m i
  change shift R (U α) (anticut N) j =
    Complex.exp (-(α j:ℂ)/N.val*Complex.I) • shift R (U 0) (anticut N) j
  rw [shift,shift,← jump_smul]
  congr 1
  funext x
  simp only [hop,color,R,MonoidHom.id_apply,U,lineLinks,lineLink,Pi.smul_apply,
    op_kron_smul,angle_character _ α,mul_smul]
  rw [smul_comm]


theorem angle_cycle (N : Side) : thetaQ (fluxAngle N) ^ ((N.val:ℤ)^2) = 1 := by
  rw [thetaQ,← Complex.exp_int_mul]
  have a : (strength N:ℂ) * (N.val:ℂ)^2 = Real.pi := by exact_mod_cast strength_sq N
  convert Complex.exp_int_mul_two_pi_mul_I (-1) using 2
  unfold fluxAngle
  push_cast
  rw [← a]
  ring

theorem angle_nat (N : Side) (k : ℤ) : ∃ n : ℕ, thetaQ (fluxAngle N) ^ n = thetaQ (fluxAngle N) ^ k := by
  have nz : thetaQ (fluxAngle N) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨(k % ((N.val:ℤ)^2)).toNat,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast pow_ne_zero 2 N.property.ne' : (((N.val:ℤ)^2) : ℤ) ≠ 0))]
  calc
    _ = thetaQ (fluxAngle N) ^ (k % ((N.val:ℤ)^2) + ((N.val:ℤ)^2) * (k / ((N.val:ℤ)^2))) := by
      rw [zpow_add₀ nz,zpow_mul,angle_cycle,one_zpow,mul_one]
    _ = _ := by rw [Int.emod_add_mul_ediv]

theorem angle_round (N : Side) (x : ℝ) :
    ∃ k : ℤ, ‖Complex.exp (-(x:ℂ)/N.val*Complex.I) - thetaQ (fluxAngle N) ^ k‖ ≤ fluxAngle N/2 := by
  let k := round (x/N.val/fluxAngle N)
  have pos : 0 < fluxAngle N := by linarith [angle_pos N]
  have small : |x/N.val - k*fluxAngle N| ≤ fluxAngle N/2 := by
    have h' := mul_le_mul_of_nonneg_right (abs_sub_round (x/N.val/fluxAngle N)) pos.le
    have e : |x/N.val/fluxAngle N - (k:ℝ)| * fluxAngle N = |x/N.val - k*fluxAngle N| := by
      rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    exact e.symm.trans_le (h'.trans (by linarith [angle_pos N]))
  let d := (x/N.val-k*fluxAngle N)/2
  have rel : Complex.exp (-(x:ℂ)/N.val*Complex.I) = cartanPhase d (0,0) * thetaQ (fluxAngle N) ^ k := by
    rw [thetaQ,← Complex.exp_int_mul]
    simp [cartanPhase,d,← Complex.exp_add]
    congr 1
    ring
  have q : ‖thetaQ (fluxAngle N) ^ k‖ = 1 := by
    rw [norm_zpow,thetaQ,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_zpow]
  refine ⟨k,?_⟩
  rw [rel,← sub_one_mul,norm_mul,q,mul_one]
  apply (cartan_phase_chord _ _).trans
  unfold d
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith

theorem angle_near (N : Side) (x : ℝ) :
    ∃ a b : ℕ, ‖Complex.exp (-(x:ℂ)/N.val*Complex.I) - thetaQ (fluxAngle N) ^ a‖ ≤ fluxAngle N/2 ∧
      ‖Complex.exp (-(x:ℂ)/N.val*Complex.I) - (star (thetaQ (fluxAngle N))) ^ b‖ ≤ fluxAngle N/2 := by
  obtain ⟨k,bound⟩ := angle_round N x
  obtain ⟨a,ha⟩ := angle_nat N k
  obtain ⟨b,hb⟩ := angle_nat N (-k)
  refine ⟨a,b,ha.symm ▸ bound,?_⟩
  rw [← inv_eq_of_mul_eq_one_left (theta_unit _),inv_pow,hb,zpow_neg,inv_inv]
  exact bound


#print axioms angle_character
#print axioms angle_offset
#print axioms angle_cycle
#print axioms angle_nat
#print axioms angle_round
#print axioms angle_near
end Actual1655.EvenFlux
