import TargetWardExponential.Sheet

/-! The sheet and signed multipliers can be compared with a row prior to solving it. The indexing uses occurrences and all subsets of the spectator list. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
open TargetContactJets TargetPlaneJets
open scoped ContDiff
variable {ι : Type*} {d : ι → ℕ}
variable {R : Type*} {G : Type*} [Group G] [Fintype G]
variable {system : R → Row d} {ρ : G →* Module.End ℝ (Data d)}
variable {K : Sheet d J} {u : Data d} {s L M S : Finset J}
variable {A B : J → Table J} {b c Z : Table J}
def incidentColumn {m n : ℕ} (a : Atom d m) (h : ℤ) (x : Chart (4*m))
    (e : d a.child + 1 = n) : Column d n where
  label := a.child
  arity := e
  budget := h - a.degree
  test := probe (merge a.dest x)
  smooth := probe_smooth _
  compact := probe_compact _

def Places (K : Sheet d J) {m : ℕ} (a : Atom d m) (h : ℤ)
    (x : Chart (4*m)) (s : Finset J) (z : ℂ) : Prop :=
  (a.factor x = 0 ∧ (z = 0 ∨ K s = none)) ∨
  (a.flipped = false ∧ a.factor x = z ∧
    ∃ e, K s = some (incidentColumn a h x e))

omit [LinearOrder J] in
theorem placement {m : ℕ} {a : Atom d m} {h : ℤ} {x : Chart (4*m)} {z : ℂ}
    (e : Places K a h x s z) (u : Data d) : numberTerm a u h x = z * numbers K u s := by
  rcases e with ⟨v,t|t⟩ | ⟨v,t,w,g⟩
  · simp [numberTerm,v,orient,t]
  · simp [numberTerm,v,orient,unused t u]
  rw [used g,evalColumn,incidentColumn,numberTerm,t,v]
  simp only [orient,Bool.false_eq_true,↓reduceIte,read_probe]

def multiplier (A : J → Table J) (s : Finset J) (ia : J × Finset J) :=
  shuffle p ia.2 (s \ ia.2) * A ia.1 ia.2 * shuffle p {ia.1} (s \ ia.2)

def generation (s : Finset J) (ia : J × Finset J) :=
  insert ia.1 (s \ ia.2)

def Registered (K : Sheet d J) (system : R → Row d) (L S : Finset J)
    (A : J → Table J) (b : Table J) :=
  ∀ s ⊆ S, ∃ (r : R) (x : Chart (4*(system r).inputs))
    (e : Fin (system r).width ≃ ↥(L ×ˢ s.powerset)),
    (system r).rhs x = b s ∧
      ∀ j, Places K ((system r).terms j) (system r).budget x
        (generation s (e j).val) (multiplier p A s (e j).val)

end
end TargetWardExponential

#print axioms TargetWardExponential.incidentColumn
#print axioms TargetWardExponential.Places
#print axioms TargetWardExponential.placement
#print axioms TargetWardExponential.multiplier
#print axioms TargetWardExponential.generation
#print axioms TargetWardExponential.Registered
