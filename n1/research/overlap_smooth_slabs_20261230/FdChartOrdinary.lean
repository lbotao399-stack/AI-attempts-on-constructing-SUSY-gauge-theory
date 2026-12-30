import FdChartGeometry
import FdGapBoxes

/-!
# All normalized factors have disjoint positive supports within a regular region
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {A : Chart T M P}
variable {n : ℕ} {p : Fin n → P} {f g : Fin n → Test} {h : List L → ℂ}
variable {W : Set (Fin n → E4)} {w b : Word R}

theorem tensor_real (a : OSInsertion.Ordinary W f) : complexTensor f = boxProfile f := by
  funext x
  unfold complexTensor boxProfile OSInsertion.tensor
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Complex.ext
  · simp
  simpa using ((a.1 i).2.1 (x i)).2

theorem ordinary_apart (c : IsCompact W) (z : W ⊆ offDiagonal n)
    (a : OSInsertion.Ordinary W f) : Apart f := by
  have k : tsupport (complexTensor f) ⊆ W := by
    rw [tensor_real a]
    exact closure_minimal (fun x hx => a.2 (show OSInsertion.tensor f x ≠ 0 from
      fun h => hx (by simp [boxProfile,h]))) c.isClosed
  rw [product_support] at k
  choose y hy using fun i => ordinary_support (a.1 i).2.2
  have m (i : Fin n) (x : E4) (hx : x ∈ tsupport (f i)) :
      ∀ j, (Function.update y i x) j ∈ tsupport (f j) := by
    intro j
    by_cases e : j = i
    · subst j
      simpa using hx
    rw [Function.update_of_ne e]
    exact hy j
  constructor
  · intro i
    refine ⟨(a.1 i).1,fun x hx => ?_⟩
    have t := z (k (show Function.update y i x ∈ Set.pi Set.univ (fun i => tsupport (f i))
      from fun j _ => m i x hx j))
    simpa using t.1 i
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx h
  let v := Function.update (Function.update y i x) j x
  have b : v ∈ Set.pi Set.univ (fun i => tsupport (f i)) := by
    intro u _
    by_cases e : u = j
    · subst u
      simpa [v] using h
    unfold v
    rw [Function.update_of_ne e]
    exact m i x hx u
  exact hij ((z (k b)).2 (by simp [v,hij]))

#print axioms FieldReconstruction.tensor_real
#print axioms FieldReconstruction.ordinary_apart
end FieldReconstruction
