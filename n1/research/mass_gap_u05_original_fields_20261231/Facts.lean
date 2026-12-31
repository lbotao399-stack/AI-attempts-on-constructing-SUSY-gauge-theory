import OriginalFields.Reflection
import OriginalFields.Recenter
import LatticeMove.Seam

/-! Two field leaves and the operator estimate from the other ordinary lattice data. -/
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

theorem ordinary_reflection (b : BoundsSplit.Leaves R z₀ D)
    (h : FiniteBounds D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (s : LatticeGap.Selection R) (a : FieldNodes.PointClauses s.S P o)
    (p : FieldNodes.RotationClauses P o) (e : Compatible D P o) :
    FieldNodes.ReflectionClauses s.S P o :=
  (ordinary_reads b s).modulo b.grid (positive_tail m b.conventions b.reflection h) m a p e

theorem reflections {D : Notes Q.tr} (b : BoundsSplit.Leaves Q.R z₀ D)
    (h : FieldNodes.ManyFields D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (a : FieldNodes.PointFunctions Q E) (p : FieldNodes.Rotations Q E)
    (e : FieldNodes.AdjointIsReflection E D) : FieldNodes.ReflectionPositivity Q E :=
  fun s => ordinary_reflection b (finite_bounds h) m s (a s) (p s) (e s)

theorem facts {D : Notes Q.tr} (b : BoundsSplit.Leaves Q.R z₀ D)
    (h : FieldNodes.ManyFields D) (m : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (t : ScalarTranslation D) (e : FieldNodes.AdjointIsReflection E D)
    (a : FieldNodes.PointFunctions Q E) (p : FieldNodes.Rotations Q E)
    (d : FieldNodes.Derivatives Q E) : FieldNodes.LatticeFacts Q E := by
  have f : FieldNodes.LatticeLeaves Q E D :=
    ⟨a,translations Q E a,p,d,reflections b h m a p e,
      seamTranslation_raw D b.grid,h,StripBound.chessboard Q E⟩
  exact f.facts b t e

#print axioms OriginalFields.ordinary_reflection
#print axioms OriginalFields.reflections
#print axioms OriginalFields.facts

end OriginalFields
end
