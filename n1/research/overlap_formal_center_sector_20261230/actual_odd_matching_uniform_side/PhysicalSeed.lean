import DoubleClock
import DoubleLap
import SiteWeyl
import PeriodPower
import ClockUpper
import UniformHarper
import ScaleInputs
import UniformClient

/-! Close the scalar input conditions on the physical signed lattice.
All size changes are exact and the spin basis is the original one. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem clock_size (N : Side) : Fintype.card (Site N) = (N.val^2)^2 := by
  simp [Site,Per,Axis,ZMod.card,← pow_mul]

theorem phase_match (N : Side) :
    Harper.phase (fluxAngle N) = thetaQ (fluxAngle N) := by
  simp [Harper.phase,fluxAngle,cartanPhase,thetaQ]

theorem phase_primitive (N : Side) : IsPrimitiveRoot (thetaQ (fluxAngle N)) (N.val^2) := by
  rw [← phase_match,Harper.phase,fluxAngle,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa only [Nat.cast_pow,strength] using
    (plane_primitive (N.val^2) (pow_ne_zero 2 N.property.ne'))

theorem matching_seed (m : Matching) (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) :
    ∃ (μ : ℝ) (v : LineSite N → ℂ), ScaleTest (fluxAngle N) (oriented N m 0) v ∧
      PlaneVector (oriented N m 0) (fluxAngle N) μ v ∧
      (oriented N m 0).chir *ᵥ v = -v := by
  obtain ⟨k,dim⟩ : ∃ k : ℕ, k+1 = N.val^2 := ⟨N.val^2 - 1,
    Nat.sub_add_cancel (by nlinarith)⟩
  have h : 400 ≤ k+1 := by rw [dim]; nlinarith
  have per : (k+1:ℝ) * fluxAngle N = 2*Real.pi := by
    rw [show (k+1:ℝ) = (N.val:ℝ)^2 by exact_mod_cast dim,fluxAngle]
    linarith [strength_sq N]
  obtain ⟨g,μ,ng,ev,lb,lo,hi⟩ := Harper.uniform_harper k (fluxAngle N) h per
  have ub := Harper.clock_upper _ (angle_pos N) (angle_small hn) per μ lo
  obtain ⟨low,high⟩ := scale_relax _ (angle_pos N) _ g ng μ lb lo hi
  let A := fun i => siteHop (N:=N) (angle (pairedLabel m) 0) (0,0) (axesOrder m i)
  have unit (i : Axis) : A i ∈ unitary (Op (Site N)) := site_unitary _ _ _
  have cyc (i : Axis) : A i ^ (k+1) = 1 := by
    rw [dim]
    exact site_period n even (pairedLabel m) (axesOrder m i)
  obtain ⟨a,b,c,d,e,f⟩ := site_weyl N m 0
  have prim : IsPrimitiveRoot (thetaQ (fluxAngle N)) (k+1) := dim.symm ▸ phase_primitive N
  obtain ⟨B,bb,bt,u,v,s,t⟩ := double_clock (A 0) (A 1) (A 2) (A 3) _ prim
    (by rw [clock_size,dim]) (unit 0) (unit 1) (unit 2) (unit 3)
    a b c d e f (cyc 0) (cyc 1) (cyc 2) (cyc 3)
  obtain ⟨left,right⟩ := double_laps _ _ _ _ _ B bb bt u v s t
  rw [← phase_match] at left right
  exact ⟨μ,scale_inputs m _ g μ ng ev ub low high B bb bt left right⟩

#print axioms clock_size
#print axioms phase_match
#print axioms phase_primitive
#print axioms matching_seed
end Actual1655.EvenFlux
