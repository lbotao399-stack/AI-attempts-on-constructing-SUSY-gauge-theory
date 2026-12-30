import PathWitness
import TwistReduce
import TwistTriangle
import ShearTriangleForm

/-! Remove the 30 phase by a second transvection on direction 3. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem triangle_energy (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N triangleLabel α
    (1-408/100*fluxAngle N) • (1:Op (LineSite N)) + fluxAngle N • trianglePlanes W ≤
        W.H * W.H := by
  obtain ⟨a,b,c,d,e,f⟩ := triangle_weyl N α
  exact triangle_square _ _ (angle_pos N) (angle_small hn) a b c d e.eq f.eq

theorem triangle_margin (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N triangleLabel α
    (4/5:ℝ) • (1:Op (LineSite N)) ≤ W.H * W.H :=
  pencil_margin _ (408/100) _ (angle_pos N) (by linarith [angle_small hn])
    _ (triangle_range _).1 (triangle_energy hn α)

theorem triangle_index (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : chargedIndex N triangleLabel α = -1 := by
  let W := firstLine N triangleLabel 0
  let V := untriangle W
  obtain ⟨a,b,c,d,f,g⟩ := untriangle_weyl N 0
  have mag : (4/5:ℝ) • (1:Op (LineSite N)) ≤ V.H * V.H :=
    pencil_margin V (306/100) _ (angle_pos N) (by linarith [angle_small hn])
      _ (both_range V).1 (shear_square_wide V _ (angle_pos N) (angle_small hn) a b c d.eq f.eq g.eq)
  have tr := pencil_frame V W 1 rfl rfl mag (triangle_margin hn 0)
    (triangle_delta W (triangle_weyl N 0).2.2.2.2.2)
  obtain ⟨X,unit,_,_,ch,hop⟩ := triangle_equiv N n even
  exact index_from_matching triangleLabel hn n even e
    (tr.symm.trans (undo_trace V hn f mag X unit ch hop)) α

theorem thin_angle (hn : 54 ≤ N.val) : fluxAngle N ≤ 22/10000 := by
  have t : (54:ℝ) ≤ N.val := by exact_mod_cast hn
  have l : (2916:ℝ) ≤ (N.val:ℝ)^2 := by nlinarith
  have r := mul_le_mul_of_nonneg_left l (strength_pos N).le
  rw [strength_sq] at r
  unfold fluxAngle
  linarith [form_pi]

#print axioms triangle_energy
#print axioms triangle_margin
#print axioms triangle_index
#print axioms thin_angle
end Actual1655.EvenFlux
