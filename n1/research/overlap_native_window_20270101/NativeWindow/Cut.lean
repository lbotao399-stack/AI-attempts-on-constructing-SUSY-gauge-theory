import NativeDelay.Apply

/-! Project each input label before evaluating either polynomial or scalar. The length, order and every test function are unchanged. -/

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

def mark (d : ℕ) (p : Mark) : Mark := (window d p.1,p.2)

def cut (d : ℕ) (w : BoundsSplit.Word) : BoundsSplit.Word :=
  w.map (mark d)

def scalar (m : ℕ → ℕ) (z : NativeDelay.Scalar) : NativeDelay.Scalar :=
  fun i N v => z i N (window (m i) v)

def notes (D : Notes tr) (m : ℕ → ℕ) : Notes tr :=
  { D with R := truncate D.R m, z := scalar m D.z }

theorem cut_nil (d : ℕ) : cut d [] = [] := rfl

theorem cut_append (d : ℕ) (a b : BoundsSplit.Word) :
    cut d (a ++ b) = cut d a ++ cut d b := List.map_append

theorem cut_smeared (R : Renormalization tr) (m : ℕ → ℕ)
    (i N : ℕ) (v : Label) (f : Test) :
    (truncate R m).smear i N v f = R.smear i N (window (m i) v) f := rfl

theorem cut_plain (R : Renormalization tr) (z : NativeDelay.Scalar)
    (m : ℕ → ℕ) (i N : ℕ) (w : BoundsSplit.Word) :
    wordVal (truncate R m) (scalar m z) i N w = wordVal R z i N (cut (m i) w) := by
  unfold wordVal wordObs cut
  congr 1
  funext U
  rw [List.map_map]
  rfl

theorem cut_ordered (R : Renormalization tr) (z : NativeDelay.Scalar)
    (m : ℕ → ℕ) (i N : ℕ) (w : BoundsSplit.Word) :
    wordO (truncate R m) (scalar m z) i N w = wordO R z i N (cut (m i) w) := by
  unfold wordO cut
  congr 1
  funext U
  rw [List.map_map]
  rfl

theorem cut_tied (R : Renormalization tr) (D : Notes tr) (m : ℕ → ℕ) :
    tiedScalar (truncate R m) (notes D m) = scalar m (tiedScalar R D) := rfl

end NativeWindow

#print axioms NativeWindow.cut_nil
#print axioms NativeWindow.cut_append
#print axioms NativeWindow.cut_smeared
#print axioms NativeWindow.cut_plain
#print axioms NativeWindow.cut_ordered
#print axioms NativeWindow.cut_tied
