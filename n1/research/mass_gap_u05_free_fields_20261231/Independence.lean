import FieldBasis.Isolation

/-! # Independence of all translated field generators -/

noncomputable section
namespace FieldBasis
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open TensorJets

/-! Independent fields, sorted derivative lists and the engineering filtration -/

open Module

theorem finite_inputs (n : ℕ) (p : Module.End ℂ Label) :
    FiniteDimensional ℂ (fresh n p) :=
  Submodule.finiteDimensional_of_le (show fresh n p ≤ Label.dim (n+2) from inf_le_left)

abbrev Node (q : ℕ → Module.End ℂ Label) (n : ℕ) :=
  Fin (finrank ℂ (fresh n (q n)))

/-- A choice of coordinates on each independent sector, prior to all lattice data. -/
def frame (q : ℕ → Module.End ℂ Label) (n : ℕ) :
    Basis (Node q n) ℂ (fresh n (q n)) :=
  haveI := finite_inputs n (q n)
  finBasis ℂ _

abbrev Column (q : ℕ → Module.End ℂ Label) :=
  (Σ n, Node q n) × IndexList

def origin (q : ℕ → Module.End ℂ Label) (n : ℕ) (j : Node q n) : Label :=
  (frame q n j).val

def vector (q : ℕ → Module.End ℂ Label) (a : Column q) : Label :=
  reverseD a.2.val (origin q a.1.1 a.1.2)

def degree (a : Column q) : ℕ := a.1.1 + 2 + 2 * a.2.val.length

def more (μ : Fin 4) (a : Column q) : Column q :=
  (a.1,⟨put μ a.2.val,List.Sorted.orderedInsert _ _ a.2.property⟩)

theorem more_degree (μ : Fin 4) (a : Column q) :
    degree (more μ a) = degree a + 2 := by
  simp only [more,degree,put_length]
  omega

theorem D_vector (μ : Fin 4) (a : Column q) :
    D μ (vector q a) = -vector q (more μ a) := by
  simp only [vector,more,reverseD_put,neg_neg]

theorem vector_level (a : Column q) : vector q a ∈ Label.dim (degree a) :=
  reverse_level _ (frame q a.1.1 a.1.2).property.1

/-! Biorthogonality of all derivative columns -/

open Module
variable {a e : Column q}


theorem dual_exists (sp : Splits q) (a : Column q) :
    ∃ L : Label →ₗ[ℂ] ℂ, L (vector q a) = 1 ∧
      ∀ e, e ≠ a → L (vector q e) = 0 := by
  obtain ⟨⟨m,i⟩,x⟩ := a
  obtain ⟨p,f,z⟩ := separated sp m x
  obtain ⟨u,h⟩ := (Basis.coord (frame q m) i).exists_extend
  have r (j : Node q m) : u (origin q m j) = if j = i then 1 else 0 := by
    change (u ∘ₗ (fresh m (q m)).subtype) (frame q m j) = _
    rw [h,Basis.coord_apply,Basis.repr_self_apply]
  refine ⟨u ∘ₗ p,?_,?_⟩
  · change u (p (reverseD x.val (frame q m i).val)) = 1
    rw [f,if_pos rfl]
    exact (r i).trans (if_pos rfl)
  rintro ⟨⟨n,j⟩,y⟩ d
  change u (p (reverseD y.val (frame q n j).val)) = 0
  by_cases v : n = m
  · subst n
    rw [f]
    by_cases e : y = x
    · subst y
      rw [if_pos rfl]
      have u : j ≠ i := fun t => d (by rw [t])
      exact (r j).trans (if_neg u)
    rw [if_neg e,map_zero]
  rw [z n v,map_zero]

theorem independent (sp : Splits q) : LinearIndependent ℂ (vector q) := by
  classical
  apply linearIndependent_iff'.2
  intro s g h a ha
  obtain ⟨L,r,z⟩ := dual_exists sp a
  have e := congrArg L h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem a ha] at e
  · simpa only [map_smul,r,smul_eq_mul,mul_one] using e
  intro j _ ne
  rw [map_smul,z j ne,smul_zero]

#print axioms FieldBasis.finite_inputs
#print axioms FieldBasis.Node
#print axioms FieldBasis.frame
#print axioms FieldBasis.Column
#print axioms FieldBasis.origin
#print axioms FieldBasis.vector
#print axioms FieldBasis.degree
#print axioms FieldBasis.more
#print axioms FieldBasis.more_degree
#print axioms FieldBasis.D_vector
#print axioms FieldBasis.vector_level
#print axioms FieldBasis.dual_exists
#print axioms FieldBasis.independent

end FieldBasis
end
