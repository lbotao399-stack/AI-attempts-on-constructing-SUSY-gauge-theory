import OriginalFields.Ordered

/-! For the field laws, only four size and positivity inputs are used from the ordered leaves. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q}
variable {X : LatticeGap.Xi.Auxiliary Q} {D : Notes Q.tr}
variable {n : FieldNodes.Names} {f : Ordered.Fields Q}

structure Four (D : Notes Q.tr) (f : Ordered.Fields Q) : Prop where
  filled : Ordered.FilledCellsO (f.notes D)
  reflection : Ordered.ReflectionPositiveO (f.notes D)
  many : Ordered.ManyFieldsO (f.notes D)
  mass : Ordered.MassComparisonO f.R f.z (f.notes D)

theorem four_of_leaves (a : Ordered.Leaves X D E n f) : Four D f :=
  ⟨a.filled,a.reflection,a.many,a.mass⟩

theorem four_plain (g : Grid D) (q : Conventions D)
    (t : ScalarTranslation D) (c : Ordered.Contact D f) (a : Four D f) :
    BoundsSplit.Leaves Q.R (tiedScalar Q.R D) D ∧ FieldNodes.ManyFields D := by
  have hz := fun i N V => (q.linear i N V).map_zero
  have e : ∀ μ, ∀ V ∈ D.G, D.θ μ V ∈ D.G := by
    intro μ V hV
    obtain ⟨_,h₁,h₂,h₃⟩ := q.orbit V hV
    exact h₂ _ (h₃ μ V h₁)
  exact ⟨⟨g,q,gridTranslation_of_raw (gridTranslation_raw D g) t,
    Ordered.reflectionPositive_of_ordered (D := f.notes D) e c.zero a.reflection,
    Ordered.filledCells_of_ordered (D := f.notes D) g.pos c.zero a.filled,
    Ordered.massComparison_of_ordered (D := f.notes D) c.massive c.zero a.mass⟩,
    Ordered.manyFields_of_ordered (D := f.notes D) hz c.zero a.many⟩

theorem four_reflect (g : Grid D) (q : Conventions D)
    (t : ScalarTranslation D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (c : Ordered.Contact D f) (a : Four D f)
    (adj : FieldNodes.AdjointIsReflection E D) (pts : FieldNodes.PointFunctions Q E)
    (rot : FieldNodes.Rotations Q E) : FieldNodes.ReflectionPositivity Q E := by
  obtain ⟨b,h⟩ := four_plain g q t c a
  exact reflections b h m pts rot adj

#print axioms OriginalFields.Four
#print axioms OriginalFields.four_of_leaves
#print axioms OriginalFields.four_plain
#print axioms OriginalFields.four_reflect

end OriginalFields
end
