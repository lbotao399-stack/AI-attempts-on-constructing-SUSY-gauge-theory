import PaperStep13MeshCore
import Mathlib.Data.Nat.Basic

namespace Paper.Step13Mesh

/-- Every terminal side that is a positive multiple of the author's
chosen 2B admits the same deterministic odd numerator construction,
once the fixed mesh Q divides 2B and 2B is chosen at least 2Q. -/
theorem every_admissible_period (Q twoB N0 : ℕ) (hQ : 0<Q)
    (hB : 2*Q≤twoB) (hQB : Q∣twoB) (hperiod : twoB∣N0)
    (hN : 0<N0) :
    ∃ m:ℕ, 2≤m ∧ N0=Q*m := by
  obtain ⟨u,hu⟩:=hQB
  obtain ⟨v,hv⟩:=hperiod
  have hu2 : 2≤u := by
    rw [hu] at hB
    exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hB) hQ
  have hvp : 0<v := by
    by_contra hh
    have hzero : v=0 := by omega
    rw [hzero,Nat.mul_zero] at hv
    omega
  refine ⟨u*v,?_ ,?_⟩
  · have h := Nat.mul_le_mul_right v hu2
    exact (show 2≤2*v by omega).trans h
  · rw [hv,hu,Nat.mul_assoc]

end Paper.Step13Mesh
#print axioms Paper.Step13Mesh.every_admissible_period
