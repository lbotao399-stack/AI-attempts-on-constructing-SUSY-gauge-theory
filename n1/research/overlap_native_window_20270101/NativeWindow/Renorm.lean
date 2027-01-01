import NativeWindow.Models
import NativeWindow.Scalars

/-! Preservation of all nine fields of the original renormalization condition, including its scalar and mass-zero requirements. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

theorem keep_renorm (a : Rising 6 m) (h : Renorm X B) :
    Renorm (auxiliary X a.2.2) (notes B m) where
  fields := NativeDelay.truncate_covariant _ h.fields
  notes := NativeDelay.truncate_covariant _ h.notes
  atZero := by
    funext i N
    change (X.R0.ren i N).comp (window (m i)) = (B.R.ren i N).comp (window (m i))
    rw [h.atZero]
  generators := h.generators
  reflection := h.reflection
  scalar := by
    intro v e i N f
    exact h.scalar (window (m i) v) (by rw [← window_parity,e,map_neg]) i N f
  linear := fun i N v => h.linear i N (window (m i) v)
  shift := scalars a.2.2 (respect h) h.shift
  plus := plus a h.plus

theorem same_six (a : Rising 6 m) (e : v ∈ Label.dim 6) (R : Renormalization tr)
    (z : NativeDelay.Scalar) (i N : ℕ) (f : Test) :
    (truncate R m).ren i N v = R.ren i N v ∧ scalar m z i N v f = z i N v f :=
  ⟨a.preserve R e i N,by rw [scalar,window_fixes (dim_mono (a.1 i) e)]⟩

end NativeWindow

#print axioms NativeWindow.keep_renorm
#print axioms NativeWindow.same_six
