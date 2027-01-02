import WindowJets.Convolution

/-! The same entry bound applies to all compressions. A single exponential ball sum on the ambient edge set pays for each row and each column. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalPathPower851 ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G : Type} [Fintype G] {A B : Matrix G G ℝ} {P Q ρ σ : ℝ} {d : G → G → ℝ}

theorem Bounds.scale (a : Bounds d ρ A P) {t : ℝ} (ht : 0 ≤ t) :
    Bounds d ρ (t • A) (t*P) := by
  refine ⟨fun i j => mul_nonneg ht (a.nn i j),mul_nonneg ht a.cost,?_,?_⟩
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (a.row i) ht
  intro j
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (a.col j) ht

theorem Bounds.rows (a : Bounds d ρ A P) (g : Geometry d) (h : 0 ≤ ρ) (i : G) :
    ∑ j, A i j ≤ P := by
  simpa using (a.shrink g h).row i

theorem Bounds.cols (a : Bounds d ρ A P) (g : Geometry d) (h : 0 ≤ ρ) (j : G) :
    ∑ i, A i j ≤ P := by
  simpa using (a.shrink g h).col j

theorem Bounds.entry (a : Bounds d ρ A P) (g : Geometry d) (h : 0 ≤ ρ) (i j : G) :
    A i j ≤ P :=
  (Finset.single_le_sum (f := fun k => A i k) (fun _ _ => a.nn _ _) (Finset.mem_univ j)).trans
    (a.rows g h i)

def decay (d : G → G → ℝ) (σ P : ℝ) : Matrix G G ℝ :=
  fun i j => P * Real.exp (-σ * d i j)

theorem decay_bounds (g : Geometry d) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (s : ∀ i, ∑ j, Real.exp (-(σ-ρ) * d i j) ≤ Q) :
    Bounds d ρ (decay d σ P) (P*Q) := by
  have e (i j : G) : decay d σ P i j * Real.exp (ρ * d i j) =
      P * Real.exp (-(σ-ρ) * d i j) := by
    rw [decay,mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine ⟨fun i j => mul_nonneg hp (Real.exp_nonneg _),mul_nonneg hp hq,?_,?_⟩
  · intro i
    simp only [e,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (s i) hp
  intro j
  simp only [e,← Finset.mul_sum]
  simpa only [g.symm j] using mul_le_mul_of_nonneg_left (s j) hp

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Bounds.scale
#print axioms XuGap.WindowJets.Bounds.rows
#print axioms XuGap.WindowJets.Bounds.cols
#print axioms XuGap.WindowJets.Bounds.entry
#print axioms XuGap.WindowJets.decay
#print axioms XuGap.WindowJets.decay_bounds
