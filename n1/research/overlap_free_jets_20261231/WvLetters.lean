import WvMonomial

/-!
# Recover a letter of every allowed bidegree with its original weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def colourLetter (a : Fin 3) (e : Bool) : Weyl →ₗ[ℂ] Alg :=
  if e then ev.comp (embedColour a) else od.comp (embedColour a)

def reached (n : ℕ) := (rawDim n).map symbol.toLinearMap

theorem one_factor (f : Factor) : onFactor f ∈ reached f.1.weight := by
  refine ⟨FreeAlgebra.ι ℂ f,?_,FreeAlgebra.lift_ι_apply _ _⟩
  exact Submodule.subset_span ⟨[f],by simp,by simp [wordWeight],by simp [LatticeGap.word]⟩

theorem generated_reached (a : Fin 3) (e : Bool) (r : ℕ) :
    generated e r ≤ (reached ((if e then 4 else 3) + 2 * r)).comap (colourLetter a e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨ds,ρ,σ,rfl,rfl⟩
  cases e
  · exact one_factor (.gluino ds ρ,a)
  · exact one_factor (.curv ds ρ σ,a)

theorem letter_reached (l : Name) (h : l.Good) : l.letter ∈ reached l.wt := by
  rcases l with ⟨i,a,k,t⟩
  let r := ∑ j, k j
  let s := ∑ j, t j
  have step (d e : Bool) (n : ℕ) (hk : r = n + if d then 0 else if e then 2 else 1)
      (ht : s = n + if d then (if e then 2 else 1) else 0)
      (w : (if e then 4 else 3) + 2 * n = r + s + 2) :
      colourLetter a e (side d (block μ k * block μb t)) ∈ reached (r + s + 2) := by
    rw [← w]
    exact generated_reached a e n (mono_generated d e n k t hk ht)
  change (r : ℤ) - (s : ℤ) = ![1,-1,2,-2] i at h
  fin_cases i
  · change (r : ℤ) - s = 1 at h
    exact step false false s (by simp; omega) (by simp) (by simp; omega)
  · change (r : ℤ) - s = -1 at h
    exact step true false r (by simp) (by simp; omega) (by simp; omega)
  · change (r : ℤ) - s = 2 at h
    exact step false true s (by simp; omega) (by simp) (by simp; omega)
  · change (r : ℤ) - s = -2 at h
    exact step true true r (by simp) (by simp; omega) (by simp; omega)

#print axioms LinearJets.colourLetter
#print axioms LinearJets.reached
#print axioms LinearJets.one_factor
#print axioms LinearJets.generated_reached
#print axioms LinearJets.letter_reached
end LinearJets
