import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace Paper.Step13Mesh
def oddRead (m : ℕ) : ℕ := 2*((m-1)/2)+1

theorem oddRead_odd (m : ℕ) : Odd (oddRead m) := by
  refine ⟨(m-1)/2,?_⟩
  unfold oddRead
  omega

theorem oddRead_bounds (m : ℕ) (hm : 2≤m) :
    0<oddRead m ∧ oddRead m≤m ∧ m≤2*oddRead m := by
  unfold oddRead
  omega

/-- Actual compatible spin mode numerator at every finite scale,
including every even multiple of the chosen terminal mesh Q. -/
theorem all_compatible_mesh (Q m L s : ℕ) (hm : 2≤m)
    (hL : Odd L) :
    Odd (oddRead m*L^s) ∧
      0<oddRead m*L^s ∧
      oddRead m*L^s≤m*L^s ∧
      (Q*(m*L^s)=(Q*m)*L^s) := by
  have h:=oddRead_bounds m hm
  have ho:Odd (oddRead m*L^s):=(oddRead_odd m).mul (show Odd (L^s) from hL.pow)
  have hLp : 0<L := by
    obtain ⟨j,hj⟩:=hL
    omega
  exact ⟨ho,mul_pos h.1 (pow_pos hLp _),Nat.mul_le_mul_right _ h.2.1,by ring⟩
end Paper.Step13Mesh
#print axioms Paper.Step13Mesh.oddRead_odd
#print axioms Paper.Step13Mesh.oddRead_bounds
#print axioms Paper.Step13Mesh.all_compatible_mesh
