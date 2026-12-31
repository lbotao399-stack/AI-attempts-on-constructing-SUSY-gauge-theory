import OriginalFields.Four

/-! The joint conclusion on the original programme, with no separate translation or continuum positivity assumption. -/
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

def FieldConclusion (Q : LatticeGap.Programme) (E : FieldNodes.Euclid Q) : Prop :=
  FixedPeriodBound Q.R ∧ LimitBound Q.R ∧ Nonempty (LatticeGap.Selection Q.R) ∧
    FieldNodes.LatticeFacts Q E

theorem assemble (g : Grid D) (q : Conventions D)
    (t : ScalarTranslation D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (c : Ordered.Contact D f) (a : Four D f) (adj : FieldNodes.AdjointIsReflection E D)
    (pts : FieldNodes.PointFunctions Q E) (rot : FieldNodes.Rotations Q E)
    (d : FieldNodes.Derivatives Q E) : FieldConclusion Q E := by
  obtain ⟨b,h⟩ := four_plain g q t c a
  exact ⟨fixedPeriodBound_of_leaves b,limitBound_of_leaves b,selection_of_leaves b,
    facts b h m t adj pts rot d⟩

theorem with_flux (r : OneMap.Renorm X D) (g : Grid D) (c : Ordered.Contact D f)
    (a : Four D f) (choice : Energy.Choice Q.tr) (flux : Energy.FluxFormula D n)
    (adj : FieldNodes.AdjointIsReflection E D)
    (pts : Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.PointFunctions Q E)
    (rot : Energy.Choice Q.tr → Energy.BoxFlux Q n → FieldNodes.Rotations Q E)
    (d : FieldNodes.Derivatives Q E) : FieldConclusion Q E := by
  have b := (four_plain g r.conventions r.shift.translation c a).1
  have box := Energy.boxFlux_of_formula b flux
  exact assemble g r.conventions r.shift.translation r.reflection c a adj
    (pts choice box) (rot choice box) d

#print axioms OriginalFields.FieldConclusion
#print axioms OriginalFields.assemble
#print axioms OriginalFields.with_flux

end OriginalFields
end
