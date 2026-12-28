import SmoothSquare

/-!
# Unit cell representatives and transport on the native grid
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

def vertex (x : Site n) : Vec := fun i => (coord x i).val / (n:ℝ)

theorem mesh_range (n : ℕ) [NeZero n] : (n:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  exact ⟨by positivity,inv_le_one_of_one_le₀ h⟩

omit [NeZero n] in
theorem vertex_range (x : Site n) : vertex x ∈ Icc (0:Vec) 1 := by
  constructor
  · intro i
    change 0 ≤ (coord x i).val / (n:ℝ)
    positivity
  · intro i
    change (coord x i).val / (n:ℝ) ≤ 1
    exact div_le_one_of_le₀ (by exact_mod_cast (coord x i).isLt.le) (by positivity)

theorem coord_next (x : Site n) (i j : Fin 4) :
    coord (advance x i) j = if i=j then coord x j+1 else coord x j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem advance_comm (x : Site n) (i j : Fin 4) :
    advance (advance x i) j = advance (advance x j) i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem step_val (x : Fin n) :
    ((x + 1 : Fin n).val : ℝ) + (if x.val+1=n then (n:ℝ) else 0) = x.val+1 := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    rw [Fin.val_add_one]
    by_cases h : x = Fin.last m
    · simp [h]
    · have p : x.val + 1 ≠ m+1 := by
        intro a
        exact h (Fin.ext (Nat.succ.inj a))
      rw [if_neg h,if_neg p]
      simp

theorem vertex_next (x : Site n) (i : Fin 4) :
    shiftVec (wind x i) (vertex (advance x i)) = vertex x + (n:ℝ)⁻¹ • e i := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  funext j
  simp only [shiftVec,vertex,coord_next,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : i=j
  · subst j
    have q := step_val (coord x i)
    rw [if_pos rfl]
    by_cases p : (coord x i).val + 1 = n
    · simp [wind,e,p] at q ⊢
      field_simp
      linarith
    · simp [wind,e,p] at q ⊢
      field_simp
      linarith
  · rw [if_neg h]
    unfold wind
    split_ifs <;> simp [e,Pi.single_apply,h,Ne.symm h]

def reference (ε : ℝ) (n : ℕ) [NeZero n] : Config n := fun p =>
  modelLink (vertex (advance p.1 p.2)) (vertex p.1) (wind p.1 p.2)
    (edge ε (n:ℝ)⁻¹ (vertex p.1) p.2) (edge_SU _ _ _ _)

def rotation (k : Shift) (x : Vec) : U := Omega (winding k) (reflected x)

theorem forward_link (ε : ℝ) (x : Site n) (i : Fin 4) :
    unitaryLink (seam (reference ε n) (x,i)) =
      edge ε (n:ℝ)⁻¹ (vertex x) i * rotation (wind x i) (vertex (advance x i)) := by
  rw [seam_matrix]
  exact model_transport _ _ _ _ _

omit [NeZero n] in
theorem shifted_edge (ε t : ℝ) (x : Vec) (i j : Fin 4) (y : Site n) :
    edge ε t (shiftVec (wind y j) x) i =
      rotation (wind y j) x * edge ε t x i * (rotation (wind y j) (x+t • e i))⁻¹ := by
  have h : shiftVec (axisWinding j) x = x+e j := by
    funext l
    simp [axisWinding,shiftVec,e,Pi.single_apply]
  rw [wind]
  split_ifs
  · rw [show (Pi.single j 1 : Shift) = axisWinding j from rfl,h,edge_seam]
    rfl
  · have a (w : Vec) : rotation 0 w = 1 := by simp [rotation,Omega,winding,theta,diagonalU_zero]
    have b : shiftVec 0 x = x := by ext l; simp [shiftVec]
    rw [a,a,b,one_mul,inv_one,mul_one]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mesh_range
#print axioms XuGap.MagneticGrid.vertex_range
#print axioms XuGap.MagneticGrid.coord_next
#print axioms XuGap.MagneticGrid.advance_comm
#print axioms XuGap.MagneticGrid.step_val
#print axioms XuGap.MagneticGrid.vertex_next
#print axioms XuGap.MagneticGrid.forward_link
#print axioms XuGap.MagneticGrid.shifted_edge
