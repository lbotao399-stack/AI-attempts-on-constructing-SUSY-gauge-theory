import WickJets.Primitives
import GroupedPaths.PathBlocks

/-! Algebra of the ordered signed paths. The intermediate index is summed only after multiplying the corresponding original occurrences. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths
variable {Ω I Y : Type} [MeasurableSpace Ω]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D α β : ℝ}
variable {J L : Type} {A B : Paths Ω α I J} {C : Paths Ω α J L}

abbrev Walks (A : Paths Ω α I J) (K : ℕ) (u : E) (D : ℝ) :=
  ∀ i j, Walk (A.get i j) K u D

variable (V : Walks A K u D) (W : Walks B K u D)

def Walks.mul [Fintype J] (T : Walks C K u D) : Walks (A.mul C) K u D :=
  fun i j => Walk.collect (fun k => (V i k).concat (T k j)) (hasSum_fintype _).summable

def Walks.add : Walks (A.add B) K u D := fun i j => (V i j).combine (W i j)

def Walks.scale (c : ℂ) : Walks (A.scale c) K u D :=
  fun i j => (Walk.scalar c).concat (V i j)

def Walks.transpose : Walks A.transpose K u D := fun j i => V i j

def Walks.adjoint : Walks A.adjoint K u D := fun j i => (V i j).conjugate

def Walks.cols {P : Paths Ω α I L} (T : Walks P K u D) : Walks (A.cols P) K u D
  | i, .inl j => V i j
  | i, .inr j => T i j

def Walks.rows {P : Paths Ω α L J} (T : Walks P K u D) : Walks (A.rows P) K u D
  | .inl i, j => V i j
  | .inr i, j => T i j

def Walks.zero : Walks (Paths.zero : Paths Ω α I J) K u D :=
  fun _ _ => Walk.empty

def Walks.unit [DecidableEq I] : Walks (Paths.unit : Paths Ω α I I) K u D := by
  intro i j
  let P := (Paths.unit : Paths Ω α I I).get i j
  let ok := fun R : Entry Ω α =>
    (∀ p, Measurable (fun z => R.value z p)) ∧ (∀ p, R.length p = 0)
  have h : ok P := by
    change ok (if i = j then Entry.constant Ω α 1 else Entry.empty Ω α)
    split
    · exact ⟨fun _ => measurable_const,fun _ => rfl⟩
    · exact ⟨fun p => (nomatch p),fun p => nomatch p⟩
  exact {
    value := fun z p _ => P.value z p
    original := fun _ _ => rfl
    measured := fun p _ => h.1 p
    bound := fun z p a => by
      change priced K a (D*P.length p) (P.bound p) (fun _ => P.value z p)
      rw [h.2,mul_zero]
      exact (constant K a (P.value z p)).enlarge le_rfl le_rfl (norm_nonneg _) (P.controls _ _)
  }

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Walks
#print axioms XuGap.WickJets.Walks.mul
#print axioms XuGap.WickJets.Walks.add
#print axioms XuGap.WickJets.Walks.scale
#print axioms XuGap.WickJets.Walks.transpose
#print axioms XuGap.WickJets.Walks.adjoint
#print axioms XuGap.WickJets.Walks.cols
#print axioms XuGap.WickJets.Walks.rows
#print axioms XuGap.WickJets.Walks.zero
#print axioms XuGap.WickJets.Walks.unit
