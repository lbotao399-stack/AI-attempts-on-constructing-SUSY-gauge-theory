import GridLift

/-!
# Cancellation of the magnetic center at every periodic square
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental plaquette)
variable {n : ℕ} [NeZero n]

theorem rotation_order (k l : Shift) (x : Vec) :
    rotation k (shiftVec l x) * rotation l x =
      crossing k l * (rotation l (shiftVec k x) * rotation k x) := by
  unfold rotation
  rw [shift_reflect,shift_reflect,Omega_cocycle,Omega_cocycle,add_comm (winding l)]
  change centralMinus^(k 0*l 1) * _ = crossing k l * (centralMinus^(l 0*k 1) * _)
  rw [crossing,_root_.zpow_sub]
  group

def segment (ε t : ℝ) (x : Vec) (i j : Fin 4) : U :=
  edge ε t x i * edge ε t (x+t • e i) j

def frameTwo (x : Site n) (i j : Fin 4) : U :=
  let y := vertex (advance (advance x i) j)
  rotation (wind x i) (shiftVec (wind x j) y) * rotation (wind x j) y

theorem frame_swap (x : Site n) (i j : Fin 4) :
    frameTwo x i j = crossing (wind x i) (wind x j) * frameTwo x j i := by
  simp only [frameTwo,advance_comm x j i]
  exact rotation_order _ _ _

def forwardTwo (A : Config n) (x : Site n) (i j : Fin 4) : U :=
  unitaryLink (seam A (x,i))*unitaryLink (seam A (advance x i,j))

theorem forward_two (ε : ℝ) (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    forwardTwo (reference ε n) x i j =
      segment ε (n:ℝ)⁻¹ (vertex x) i j * frameTwo x i j := by
  have w : shiftVec (wind x j) (vertex (advance (advance x i) j)) =
      vertex (advance x i) + (n:ℝ)⁻¹ • e j := by
    rw [← wind_other x i j h,vertex_next]
  simp only [forwardTwo,forward_link,wind_other x i j h,frameTwo,w,segment]
  rw [← vertex_next x i,shifted_edge]
  group

theorem seam_two (A : Config n) (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    forwardTwo A x i j * (forwardTwo A x j i)⁻¹ =
      crossing (wind x i) (wind x j) * coverSquare A x i j := by
  apply Units.ext
  rw [forwardTwo,forwardTwo,_root_.mul_inv_rev,←mul_assoc]
  exact plaquette_conversion A x i j h

theorem square_on_grid (ε : ℝ) (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    coverSquare (reference ε n) x i j = modelSquare ε (n:ℝ)⁻¹ (vertex x) i j := by
  apply mul_left_cancel (a := crossing (wind x i) (wind x j))
  rw [←seam_two _ _ _ _ h,forward_two ε x i j h,forward_two ε x j i h.symm,
    frame_swap x i j,←mul_assoc,←crossing_center]
  unfold segment modelSquare
  group

theorem reference_uniform (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (x : Site n) (i j : Fin 4), i ≠ j →
      ‖(coverSquare (reference ε n) x i j:Mat)-1‖ ≤ C*(n:ℝ)⁻¹^2 := by
  obtain ⟨C,p,b⟩ := square_uniform ε
  refine ⟨C,p,?_⟩
  intro n _ x i j h
  rw [square_on_grid ε x i j h]
  exact b i j _ (vertex_range x) _ (mesh_range n)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rotation_order
#print axioms XuGap.MagneticGrid.frame_swap
#print axioms XuGap.MagneticGrid.forward_two
#print axioms XuGap.MagneticGrid.seam_two
#print axioms XuGap.MagneticGrid.square_on_grid
#print axioms XuGap.MagneticGrid.reference_uniform
