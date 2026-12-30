import JetFields

/-!
# The solution space is complex linear at every derivative order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01

theorem exterior_zero (ρ σ : Fin 4) : exteriorD 0 ρ σ = 0 := by
  change partialD ρ (0 : VectorField) - partialD σ (0 : VectorField) = 0
  rw [partial_zero,partial_zero,sub_self]

theorem flat_zero (ds : List (Fin 4)) : flat ds 0 = 0 := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change partialD μ (flat ds 0) = 0
    rw [ih,partial_zero]

theorem solution_zero (e : Bool) : solution e 0 := by
  refine ⟨fun μ => contDiff_const,?_⟩
  cases e <;> simp [potential,spinSolution,exterior_zero,partial_zero]

theorem solution_add {e : Bool} {A B : Configuration} (h : solution e A) (g : solution e B) :
    solution e (A+B) := by
  refine ⟨fun μ => (h.1 μ).add (g.1 μ),?_⟩
  cases e
  · have a : spinSolution A := h.2
    have b : spinSolution B := g.2
    change spinSolution (A+B)
    intro α x
    simp only [Pi.add_apply,partial_add _ (h.1 _) (g.1 _),smul_add,Finset.sum_add_distrib,a α x,b α x,
      zero_add]
  · have a : potential A := h.2
    have b : potential B := g.2
    change potential (A+B)
    constructor
    · intro x
      simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,a.1 x,b.1 x,zero_add]
    · intro ν x
      simp only [exterior_add h.1 g.1,
        partial_add _ (smooth_exterior h.1 _ _) (smooth_exterior g.1 _ _),Pi.add_apply,
        Finset.sum_add_distrib,a.2 ν x,b.2 ν x,zero_add]

theorem partial_smul (μ : Fin 4) {v : VectorField} (h : ContDiff ℝ ∞ v) (c : ℂ) :
    partialD μ (c • v) = c • partialD μ v := partialD_smul _ h _

theorem solution_smul {e : Bool} {A : Configuration} (h : solution e A) (c : ℂ) :
    solution e (c • A) := by
  refine ⟨fun μ => (h.1 μ).const_smul c,?_⟩
  cases e
  · have a : spinSolution A := h.2
    change spinSolution (c • A)
    intro α x
    simp only [Pi.smul_apply,partial_smul _ (h.1 _)]
    simp_rw [smul_comm (gammaSpin _ _ _) c,← Finset.smul_sum,a α x,smul_zero]
  · have a : potential A := h.2
    change potential (c • A)
    constructor
    · intro x
      simp only [Pi.smul_apply,smul_comm ((x _ : ℝ) : ℂ) c,← Finset.smul_sum,a.1 x,smul_zero]
    · intro ν x
      simp only [exterior_smul h.1,partial_smul _ (smooth_exterior h.1 _ _),Pi.smul_apply,
        ← Finset.smul_sum,a.2 ν x,smul_zero]

theorem jet_add {e : Bool} {A B : Configuration} (h : solution e A) (g : solution e B)
    (p : Factor) : jet (A+B) e p = jet A e p + jet B e p := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;> cases e <;>
    simp only [jet,Bool.false_eq_true,↓reduceIte,Pi.add_apply,exterior_add h.1 g.1,
      flat_add _ (h.1 _) (g.1 _),flat_add _ (smooth_exterior h.1 _ _) (smooth_exterior g.1 _ _),
      zero_add]

theorem jet_smul {e : Bool} {A : Configuration} (h : solution e A) (c : ℂ) (p : Factor) :
    jet (c • A) e p = c * jet A e p := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;> cases e <;>
    simp only [jet,Bool.false_eq_true,↓reduceIte,Pi.smul_apply,exterior_smul h.1,
      flat_smul _ (h.1 _),flat_smul _ (smooth_exterior h.1 _ _),mul_zero,smul_eq_mul]

def values (e : Bool) (s : Finset Factor) : Submodule ℂ (↥s → ℂ) where
  carrier := {v | ∃ A : Configuration, solution e A ∧ ∀ i : ↥s, jet A e i.val = v i}
  zero_mem' := by
    refine ⟨0,solution_zero e,fun i => ?_⟩
    have a := jet_smul (solution_zero e) 0 i.val
    simpa only [smul_zero,zero_mul] using a
  add_mem' := by
    rintro x y ⟨A,h,a⟩ ⟨B,g,b⟩
    exact ⟨A+B,solution_add h g,fun i => by rw [jet_add h g,a,b];rfl⟩
  smul_mem' := by
    rintro c x ⟨A,h,a⟩
    exact ⟨c • A,solution_smul h c,fun i => by rw [jet_smul h,a];rfl⟩

#print axioms LinearJets.exterior_zero
#print axioms LinearJets.flat_zero
#print axioms LinearJets.solution_zero
#print axioms LinearJets.solution_add
#print axioms LinearJets.partial_smul
#print axioms LinearJets.solution_smul
#print axioms LinearJets.jet_add
#print axioms LinearJets.jet_smul
#print axioms LinearJets.values
end LinearJets
