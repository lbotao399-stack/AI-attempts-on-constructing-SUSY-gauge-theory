import OriginalFields.Period
import MassLift.Recenter

/-! Only pointwise boundedness in the cutoff is needed for the change of centering. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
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
open MassLift

def Restricted (D : Notes tr) (𝓐 : Finset Label) : Notes tr := {D with G := 𝓐}

def InteriorBound (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (δ : ℝ) (w : Word), 0 < δ → (∀ p ∈ w, p.1 ∈ D.G) →
    Inside tr i δ w → w.Pairwise (Sep δ) → LateBound (fun N => wordVal D.R D.z i N w)

def FiniteBounds (D : Notes tr) : Prop :=
  ∀ A : Finset Label, StripBound.Family D A → ∀ᶠ i in atTop, InteriorBound (Restricted D A) i

theorem finite_bounds (m : FieldNodes.ManyFields D) : FiniteBounds D := by
  intro A f
  obtain ⟨C,K,r,h⟩ := m A f.ok
  filter_upwards [h] with i b δ w hd l u s
  let d := min δ 1
  have y : 0 < d := lt_min hd zero_lt_one
  have a : Inside tr i d w := by
    intro p hp x hx μ
    exact (u p hp x hx μ).trans (sub_le_sub_left (min_le_left _ _) _)
  have z : w.Pairwise (Sep d) :=
    s.imp fun {_ _} v x hx y hy => (min_le_left δ 1).trans (v x hx y hy)
  exact ⟨_,b d w y (min_le_right _ _) l a z⟩

theorem restrict_positive (h : ReflectionPositive D) (a : StripBound.Family D 𝓐) :
    ReflectionPositive (Restricted D 𝓐) := by
  filter_upwards [h] with i g μ δ hd n W x
  exact g μ δ hd n W fun j =>
    ⟨fun p hp => a.ok _ ((x j).1 p hp),(x j).2⟩

#print axioms OriginalFields.Restricted
#print axioms OriginalFields.InteriorBound
#print axioms OriginalFields.FiniteBounds
#print axioms OriginalFields.finite_bounds
#print axioms OriginalFields.restrict_positive

end OriginalFields
end
