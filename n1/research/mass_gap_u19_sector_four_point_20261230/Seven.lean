import SectorFourth.Difference

/-! The ordered four-letter word and all six pairs, with no permutation of any pair. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}

abbrev Marks (T : Theory) := Fin 4 → T.L × Test

def tests (T : Theory) (p : Marks T) : Prop :=
  ∀ j, (p j).1 ∈ T.dim 6 ∧ HasCompactSupport (p j).2 ∧ balanced (p j).2

def rows {A : Type} (p : Fin 4 → A) : Fin 7 → List A :=
  ![[p 0,p 1,p 2,p 3],[p 0,p 1],[p 2,p 3],[p 0,p 2],[p 1,p 3],[p 0,p 3],[p 1,p 2]]

theorem row_mark {A : Type} (p : Fin 4 → A) (j : Fin 7) {x : A} (hx : x ∈ rows p j) :
    ∃ i : Fin 4, p i = x := by
  have h : ∀ i : Fin 4, ∃ b, p b = p i := fun i => ⟨i,rfl⟩
  fin_cases j <;> simp [rows] at hx <;> aesop

theorem row_bound {p : Marks T} (h : tests T p) (j : Fin 7) :
    bounded (T := T) (rows p j) := by
  intro x hx
  obtain ⟨i,rfl⟩ := row_mark p j hx
  exact (h i).2.1

def defect (v : Fin 7 → ℂ) : ℂ :=
  v 0 - (v 1 * v 2 + v 3 * v 4 + v 5 * v 6)

theorem defect_limit {v : Fin 7 → ℕ → ℂ} {c : Fin 7 → ℂ}
    (h : ∀ j, Tendsto (v j) atTop (𝓝 (c j))) :
    Tendsto (fun n => defect (fun j => v j n)) atTop (𝓝 (defect c)) :=
  (h 0).sub ((((h 1).mul (h 2)).add ((h 3).mul (h 4))).add ((h 5).mul (h 6)))

theorem wick (h : Fields T) {p : Marks T} (ht : tests T p) (g : GaussFour T) :
    defect (fun j => vev T (rows p j)) = 0 := by
  have he := g (fun j => (p j).1) (fun j => (ht j).1) (fun j => (p j).2)
    (fun j => (ht j).2.1)
  dsimp only at he
  simp only [centred_eq h _ (ht 0).2.2,centred_eq h _ (ht 1).2.2,
    centred_eq h _ (ht 2).2.2,centred_eq h _ (ht 3).2.2] at he
  exact sub_eq_zero.mpr he

#print axioms SectorFourth.Marks
#print axioms SectorFourth.tests
#print axioms SectorFourth.rows
#print axioms SectorFourth.row_mark
#print axioms SectorFourth.row_bound
#print axioms SectorFourth.defect
#print axioms SectorFourth.defect_limit
#print axioms SectorFourth.wick

end SectorFourth
end
