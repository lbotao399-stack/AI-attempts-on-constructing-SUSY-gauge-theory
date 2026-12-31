import ThermalWords.SharpMinors

/-! Unitary triangularization for a prescribed list of rows. The list can repeat indices and the original matrix can be singular. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {r B : ℝ}

def Triangular (T : Kernel N) (w : Fin k → Fin N) :=
  ∀ i : Fin k, ∀ j : Fin N, i.val < j.val → T (w i) j = 0

theorem earlier_row {b : Fin N} {i : ℕ} (h : i < k)
    (row : ∀ c : Fin N, i < c.val → X b c = 0)
    (fixes : ∀ c : Fin N, c.val < k → ∀ j, T c j = basisRow c j)
    (j : Fin N) (g : i < j.val) : (X*T) b j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge i c.val with p|p
  · rw [row c p,zero_mul]
  · have e : c ≠ j := by intro e; subst j; omega
    rw [fixes c (by omega),basisRow,if_neg e,mul_zero]

theorem make_triangle (X : Kernel N) (w : Fin k → Fin N) (hk : k ≤ N) :
    ∃ T : Kernel N, star T * T = 1 ∧ Triangular (X*T) w := by
  induction k with
  | zero => exact ⟨1,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A,u,t⟩ := ih (fun i => w i.castSucc) (by omega)
    let p : Fin N := ⟨k,by omega⟩
    let s := Finset.univ.filter (fun j : Fin N => k < j.val)
    obtain ⟨B,v,f,g⟩ := zero_columns (X*A) (w (Fin.last k)) p s (by simp [p,s])
    have e (c : Fin N) (hc : c.val < k) : ∀ j, B c j = basisRow c j := by
      exact f c (by intro h; subst c; exact Nat.lt_irrefl _ hc)
        (by simp only [s,Finset.mem_filter]; omega)
    refine ⟨A*B,mul_unitary u v,?_⟩
    rw [← Matrix.mul_assoc]
    intro i
    refine Fin.lastCases ?_ (fun q => ?_) i
    · exact fun j hj => g j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    · exact earlier_row q.isLt (t q) e

#print axioms BoundaryWords.Triangular
#print axioms BoundaryWords.earlier_row
#print axioms BoundaryWords.make_triangle

end BoundaryWords
end
