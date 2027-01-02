import GroupedPaths.InverseFormula

/-! Entrywise measurability on the original field space, including the total matrix inverse used by the Gram formula. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open Matrix MeasureTheory
open scoped Matrix
variable {Ω l m n : Type} [MeasurableSpace Ω]

def MeasurableEntries (A : Ω → Matrix m n ℂ) : Prop :=
  ∀ i j, Measurable (fun x => A x i j)

variable {A B : Ω → Matrix m n ℂ}

theorem MeasurableEntries.const (c : Matrix m n ℂ) : MeasurableEntries (fun _ : Ω => c) :=
  fun _ _ => measurable_const

theorem MeasurableEntries.add (h : MeasurableEntries A) (k : MeasurableEntries B) :
    MeasurableEntries (fun x => A x + B x) := fun i j => (h i j).add (k i j)

theorem MeasurableEntries.sub (h : MeasurableEntries A) (k : MeasurableEntries B) :
    MeasurableEntries (fun x => A x - B x) := fun i j => (h i j).sub (k i j)

theorem MeasurableEntries.mul [Fintype n] {D : Ω → Matrix n l ℂ}
    (h : MeasurableEntries A) (k : MeasurableEntries D) :
    MeasurableEntries (fun x => A x * D x) :=
  fun i j => Finset.measurable_fun_sum (f := fun r x => A x i r * D x r j)
    _ (fun r _ => (h i r).mul (k r j))

theorem MeasurableEntries.transpose (h : MeasurableEntries A) :
    MeasurableEntries (fun x => (A x)ᵀ) := fun i j => h j i

theorem MeasurableEntries.adjoint (h : MeasurableEntries A) :
    MeasurableEntries (fun x => (A x)ᴴ) := fun i j => continuous_star.measurable.comp (h j i)

theorem MeasurableEntries.cols {D : Ω → Matrix m l ℂ}
    (h : MeasurableEntries A) (k : MeasurableEntries D) :
    MeasurableEntries (fun x => fromCols (A x) (D x)) := by
  rintro i (j|j)
  · exact h i j
  · exact k i j

theorem MeasurableEntries.rows {D : Ω → Matrix l n ℂ}
    (h : MeasurableEntries A) (k : MeasurableEntries D) :
    MeasurableEntries (fun x => fromRows (A x) (D x)) := by
  rintro (i|i) j
  · exact h i j
  · exact k i j

variable [Fintype n] [DecidableEq n] {U : Ω → Matrix n n ℂ}

theorem MeasurableEntries.det (h : MeasurableEntries U) : Measurable (fun x => (U x).det) := by
  have c : Continuous (fun u : n → n → ℂ => (Matrix.of u).det) :=
    Continuous.matrix_det (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  exact c.measurable.comp (measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (h i)))

theorem MeasurableEntries.inv (h : MeasurableEntries U) :
    MeasurableEntries (fun x => (U x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine h.det.inv.mul (MeasurableEntries.det ?_)
  intro u v
  simp only [Matrix.updateRow_apply]
  by_cases e : u = j
  · simp only [if_pos e]
    exact measurable_const
  · simp only [if_neg e]
    exact h u v

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.MeasurableEntries
#print axioms XuGap.GroupedPaths.MeasurableEntries.const
#print axioms XuGap.GroupedPaths.MeasurableEntries.add
#print axioms XuGap.GroupedPaths.MeasurableEntries.sub
#print axioms XuGap.GroupedPaths.MeasurableEntries.mul
#print axioms XuGap.GroupedPaths.MeasurableEntries.transpose
#print axioms XuGap.GroupedPaths.MeasurableEntries.adjoint
#print axioms XuGap.GroupedPaths.MeasurableEntries.cols
#print axioms XuGap.GroupedPaths.MeasurableEntries.rows
#print axioms XuGap.GroupedPaths.MeasurableEntries.det
#print axioms XuGap.GroupedPaths.MeasurableEntries.inv
