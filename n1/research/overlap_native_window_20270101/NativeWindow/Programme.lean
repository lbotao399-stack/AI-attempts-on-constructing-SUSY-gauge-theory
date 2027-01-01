import NativeWindow.Diagonal
import NativeWindow.Renorm

/-! One window is shared by both masses, the tied scalar, the ordered fields and the reflected rows. -/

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

def massiveAt (B : Notes P.tr) (o : Ordered.Fields P) :=
  BridgeAt B.G P.R (tiedScalar P.R B) o.R o.z

def zeroAt (B : Notes P.tr) (o : Ordered.Fields P) :=
  BridgeAt (tr := massless P.tr) B.G B.R B.z (atZero o.R0) o.z0

def AllAt (B : Notes P.tr) (o : Ordered.Fields P) (r s : Orders) (d i : ℕ) :=
  massiveAt B o r d i ∧ zeroAt B o s d i ∧ PositiveAt (o.notes B) d i

theorem both {r s : Orders} (a : Before (AllAt B o r s) m)
    (p : Tendsto m atTop atTop) (e : Respect B) :
    FixedWords.ContactN (P := program P m p) (notes B m) (fields o p) := by
  constructor
  · change ContactIsLowerN B.G (truncate P.R m) (tiedScalar (truncate P.R m) (notes B m))
      (truncate o.R m) (scalar m o.z)
    rw [cut_tied]
    exact lowerN (r := r) e.1 (a.mono (R := massiveAt B o r) fun _ _ h => h.1)
  · exact lowerN (m := m) (r := s) (R := B.R) (R' := atZero o.R0) (z := B.z) (z' := o.z0)
      e.1 (a.mono (R := zeroAt B o s) fun _ _ h => h.2.1)

theorem both_all {r : Orders} {s : ℕ → Finset Label → ℕ}
    (a : Before (AllAt B o r (fun j A _ => s j A)) m)
    (p : Tendsto m atTop atTop) (e : Respect B) :
    Ordered.Contact (P := program P m p) (notes B m) (fields o p) := by
  refine ⟨(both a p e).massive,?_⟩
  exact lowerAll (m := m) (r := s) (R := B.R) (R' := atZero o.R0) (z := B.z) (z' := o.z0)
    e.1 (a.mono (R := zeroAt B o (fun j A _ => s j A)) fun _ _ h => h.2.1)

theorem rows {r s : Orders} (a : Before (AllAt B o r s) m)
    (p : Tendsto m atTop atTop) (e : Respect B) :
    ReflectionPositiveO ((fields o p).notes (notes B m)) :=
  positive (m := m) (D := o.notes B) e
    (a.top.mono fun _ h => h.2.2)

end NativeWindow

#print axioms NativeWindow.both
#print axioms NativeWindow.both_all
#print axioms NativeWindow.rows
