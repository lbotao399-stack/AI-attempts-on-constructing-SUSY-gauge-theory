import AnglePhase
import AngleShift

/-! Homogeneous estimates after a magnetic translation. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem angle_spin_unit (θ : ℝ) (a b c d : ℕ) (i : Axis) :
    star (thetaSpinPhases θ a b c d i) * thetaSpinPhases θ a b c d i = 1 := by
  have p : thetaQ θ * star (thetaQ θ) = 1 := by rw [mul_comm,theta_unit]
  have z : (starRingEnd ℂ) (thetaQ θ) * thetaQ θ = 1 := theta_unit θ
  have r : thetaQ θ * (starRingEnd ℂ) (thetaQ θ) = 1 := p
  fin_cases i <;> simp [thetaSpinPhases,star_pow,← mul_pow,z,r]

theorem angle_rephase {N : Side} (m : Matching)
    (u : LineSite N → ℂ) (s : ScaleTest (fluxAngle N) (oriented N m 0) u)
    (a b c d : ℕ) :
    ∃ y, ScaleTest (fluxAngle N) (rephase (oriented N m 0) (thetaSpinPhases (fluxAngle N) a b c d) (angle_spin_unit (fluxAngle N) a b c d)) y := by
  obtain ⟨_,z,w,l,r,x,y⟩ := paired_table m
  obtain ⟨C,hc,comm,hop⟩ := theta_spin_move _ (oriented N m 0)
    (pair_at N m 0 0 1 z) (pair_at N m 0 2 3 w) (oriented_cross m 0 N 0 2 l)
    (oriented_cross m 0 N 0 3 r) (oriented_cross m 0 N 1 2 x) (oriented_cross m 0 N 1 3 y) a b c d
  refine ⟨_,move_scale_test _ _ _ u s C hc ?_ comm.symm.eq⟩
  intro i
  change _ = (thetaSpinPhases (fluxAngle N) a b c d i • (oriented N m 0).T i) * C
  rw [Matrix.smul_mul,hop]

variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem scale_offset (hn : 20 ≤ N.val) (u : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) u) :
    ∃ y, ShiftTest (fluxAngle N) (oriented N m α) y := by
  obtain ⟨_,a,_,sa⟩ := angle_near N (α (axesOrder m 0))
  obtain ⟨b,_,sb,_⟩ := angle_near N (α (axesOrder m 1))
  obtain ⟨_,c,_,sc⟩ := angle_near N (α (axesOrder m 2))
  obtain ⟨d,_,sd,_⟩ := angle_near N (α (axesOrder m 3))
  have near (i : Axis) : ‖Complex.exp (-(α (axesOrder m i):ℂ)/N.val*Complex.I) -
      thetaSpinPhases (fluxAngle N) a b c d i‖ ≤ fluxAngle N/2 := by
    fin_cases i
    · exact sa
    · exact sb
    · exact sc
    · exact sd
  obtain ⟨y,test⟩ := angle_rephase m u s a b c d
  refine ⟨y,shift_scale_test _ (angle_pos N) (angle_small hn) _ _ y test (oriented_selector N m α).symm ?_⟩
  intro i
  change ‖thetaSpinPhases (fluxAngle N) a b c d i • (oriented N m 0).T i - (oriented N m α).T i‖ ≤ _
  rw [norm_sub_rev,angle_offset m α i,← sub_smul,norm_smul,
    CStarRing.norm_of_mem_unitary ((oriented N m 0).shiftU i),mul_one]
  exact near i


#print axioms angle_spin_unit
#print axioms angle_rephase
#print axioms scale_offset
end Actual1655.EvenFlux
