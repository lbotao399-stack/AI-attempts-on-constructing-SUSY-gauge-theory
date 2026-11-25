-- SPDX-License-Identifier: Apache-2.0
import OctoberBareTadpoleInsertions
import OctoberBareVectorRegulator
import OctoberBareGhostBubble

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix

private theorem transverse_ghost_matrix {G : Gauge} (b : G.ColorIndex) (p k : Momentum)
    (orth : p 1=0) : (quarry G).spot (coord 1,b) p k =
    (-2*Complex.I*Complex.sin (k 1)) • shunt (tintX b) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [vac_only i,vac_only j,quarry_ghost_phase]
  change (Complex.exp (Complex.I * -(k 1+p 1))-1 - (Complex.exp (Complex.I*k 1)-1)) *
    tintX b u v = _ * tintX b u v
  rw [orth,add_zero]
  congr 1
  rw [Complex.sin,mul_comm Complex.I (-(k 1)),mul_comm Complex.I (k 1)]
  linear_combination (Complex.exp (-(k 1)*Complex.I)-Complex.exp ((k 1)*Complex.I)) * Complex.I_mul_I

/-- Exact regulated tadpole numerator. The direct two-field ghost insertion is
    constant in the external momentum; the two ordered one-field insertions retain
    their distinct shifted denominators. -/
theorem chisel_tadpole_trace (G : Gauge) (simple : G.Simple) (b : G.ColorIndex) (p k : Momentum)
    (μ : ℝ) (mass : 0<μ) (pk : star p=p) (kk : star k=k) (orth : p 1=0) :
    let x := (soda μ k)⁻¹
    let coeff (v : ℂ) := (μ:ℂ)^20*(9*x^10*v+8*x^9*v^2+7*x^8*v^3+6*x^7*v^4+
      5*x^6*v^5+4*x^5*v^6+3*x^4*v^7+2*x^3*v^8+x^2*v^9)
    let a : Fslot G := (coord 1,b)
    trace ((chisel G μ).arch a a (-p) p k) =
      (-9*(μ:ℂ)^20*x^10)*trace ((quarry G).arch a a 0 0 k) +
        4*(G.casimir:ℂ)*(Complex.sin (k 1))^2*
          (coeff ((soda μ (k+p))⁻¹)+coeff ((soda μ (k+-p))⁻¹)) := by
  intro x coeff a
  have no : (-p) 1=0 := by rw [Pi.neg_apply,orth,neg_zero]
  have plus : (k+p) 1=k 1 := by rw [Pi.add_apply,orth,add_zero]
  have minus : (k+-p) 1=k 1 := by rw [Pi.add_apply,no,add_zero]
  have arch := chisel_two_insertions a a p k μ mass pk kk
  change (chisel G μ).arch a a (-p) p k =
    (-9*(μ:ℂ)^20*x^10) • (quarry G).arch a a (-p) p k +
    coeff ((soda μ (k+p))⁻¹) • ((quarry G).spot a (-p) (k+p)*(quarry G).spot a p k) +
    coeff ((soda μ (k+-p))⁻¹) • ((quarry G).spot a p (k+-p)*(quarry G).spot a (-p) k) at arch
  rw [arch,quarry_arch_opposite]
  dsimp only [a]
  rw [transverse_ghost_matrix b (-p) (k+p) no,transverse_ghost_matrix b p k orth,
    transverse_ghost_matrix b p (k+-p) orth,transverse_ghost_matrix b (-p) k no,plus,minus]
  simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    shuntTrace,tintTrace b simple,smul_eq_mul]
  linear_combination -4*(G.casimir:ℂ)*(Complex.sin (k 1))^2*
    (coeff ((soda μ (k+p))⁻¹)+coeff ((soda μ (k+-p))⁻¹))* Complex.I_mul_I

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.chisel_tadpole_trace
