import NativeWindow.Fixed

/-! The ordinary and ordered vacuum subtractions are evaluated after the same projection, including on any selected pair of subsequences. -/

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
theorem ordered_mean (R : Renormalization tr) (m : ℕ → ℕ) (i N : ℕ) (w : BoundsSplit.Word) :
    corrAO (truncate R m) i N w = corrAO R i N (cut (m i) w) :=
  cut_ordered R (meanO R) m i N w

theorem ordered_event (R : Renormalization tr) (p : Tendsto m atTop atTop)
    (w : BoundsSplit.Word) : ∀ᶠ i in atTop, ∀ N, corrAO (truncate R m) i N w = corrAO R i N w := by
  filter_upwards [list_fixed p w] with i e
  intro N
  rw [ordered_mean,e]

theorem on_pair (R : Renormalization tr) (p : Tendsto m atTop atTop)
    {a : ℕ → ℕ} (u : StrictMono a) (w : BoundsSplit.Word) :
    ∀ᶠ i in atTop, ∀ N, corrAO (truncate R m) (a i) N w = corrAO R (a i) N w :=
  u.tendsto_atTop.eventually (ordered_event R p w)

theorem plain_mean (R : Renormalization tr) (m : ℕ → ℕ) (i N : ℕ) (w : BoundsSplit.Word) :
    LatticeGap.Xi.corrA (truncate R m) i N w = LatticeGap.Xi.corrA R i N (cut (m i) w) :=
  cut_plain R (fun i N v f => LatticeGap.expect (tr.β i N) (tr.m i N) (R.smear i N v f)) m i N w

theorem ordinary (R : Renormalization tr) (m : ℕ → ℕ) (i N : ℕ)
    (V : Fin n → Label) (f : Fin n → Test) :
    (truncate R m).corr i N V f = R.corr i N (fun j => window (m i) (V j)) f := rfl

end NativeWindow

#print axioms NativeWindow.ordered_mean
#print axioms NativeWindow.ordered_event
#print axioms NativeWindow.on_pair
#print axioms NativeWindow.plain_mean
#print axioms NativeWindow.ordinary
