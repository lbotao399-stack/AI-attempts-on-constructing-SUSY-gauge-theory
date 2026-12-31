import OriginalFields.Facts
import LatticeDag.Ordered.Root
import LatticeDag.Energy.Flux

/-! Apply the ordinary argument to precisely the fields used in the ordered construction. -/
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

theorem original_bounds (r : OneMap.Renorm X D) (g : Grid D)
    (c : Ordered.Contact D f) (a : Ordered.Leaves X D E n f) :
    BoundsSplit.Leaves Q.R (tiedScalar Q.R D) D := by
  have p := Ordered.plain_of_ordered r g.pos c a
  exact ⟨g,r.conventions,gridTranslation_of_raw (gridTranslation_raw D g) r.shift.translation,
    p.reflection,p.filled,p.mass⟩

theorem original_facts (r : OneMap.Renorm X D) (g : Grid D)
    (c : Ordered.Contact D f) (a : Ordered.Leaves X D E n f)
    (choice : Energy.Choice Q.tr) (flux : Energy.FluxFormula D n)
    (adj : FieldNodes.AdjointIsReflection E D)
    (pts : Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.PointFunctions Q E)
    (rot : Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.Rotations Q E)
    (d : FieldNodes.Derivatives Q E) : FieldNodes.LatticeFacts Q E := by
  have b := original_bounds r g c a
  have box := Energy.boxFlux_of_formula b flux
  exact facts b (Ordered.plain_of_ordered r g.pos c a).many r.reflection
    r.shift.translation adj (pts choice box) (rot choice box) d

#print axioms OriginalFields.original_bounds
#print axioms OriginalFields.original_facts

end OriginalFields
end
