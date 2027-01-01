import NativeDelay.Apply

/-! Every original pair of subsequences is retained, with exactly the same Schwinger function, in both directions. -/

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

open NativeDelay (Alphabet alphabet_cut)
variable {S : Schwinger}

theorem on_sub (a : Alphabet R R') {p c : ℕ → ℕ} (u : StrictMono p) (v : StrictMono c) :
    Alphabet (R.sub p c u v) (R'.sub p c u v) := by
  intro B
  filter_upwards [u.tendsto_atTop.eventually (a B)] with i h
  exact v.tendsto_atTop.eventually h

theorem reverse (a : Alphabet R R') : Alphabet R' R := by
  intro B
  filter_upwards [a B] with i h
  filter_upwards [h] with N q
  exact fun x k => (q x k).symm

theorem same_limit (a : Alphabet R R') (h : LimitIs R S) : LimitIs R' S := by
  obtain ⟨box,b⟩ := h
  refine ⟨box,fun k V f g => ?_⟩
  obtain ⟨p,t⟩ := b k V f g
  refine ⟨?_,t⟩
  filter_upwards [p,a.corr V] with i e l
  exact e.congr' (l.mono fun N q => q f)

def move (a : Alphabet R R') (s : Selection R) : Selection R' :=
  ⟨s.p,s.c,s.hp,s.hc,s.S,same_limit (on_sub a s.hp s.hc) s.limit⟩

def choices (a : Alphabet R R') : Selection R ≃ Selection R' where
  toFun := move a
  invFun := move (reverse a)
  left_inv _ := rfl
  right_inv _ := rfl

def program (P : Programme) (m : ℕ → ℕ) (p : Tendsto m atTop atTop) : Programme :=
  ⟨P.tr,truncate P.R m,fun s => P.limit ((choices (alphabet_cut P.R p)).symm s)⟩

theorem same_mixture (P : Programme) (p : Tendsto m atTop atTop) (s : Selection P.R) :
    (program P m p).limit (choices (alphabet_cut P.R p) s) = P.limit s := rfl

end NativeWindow

#print axioms NativeWindow.on_sub
#print axioms NativeWindow.reverse
#print axioms NativeWindow.same_limit
#print axioms NativeWindow.same_mixture
