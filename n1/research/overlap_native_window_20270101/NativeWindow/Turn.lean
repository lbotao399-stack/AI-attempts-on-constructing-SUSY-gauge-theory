import NativeWindow.Fixed

/-! The quarter character is measured modulo the pointwise exterior kernel. Agreement is required separately for each projected seed. -/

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
open NullTwist OrderedIndex LatticeCharacter

theorem turn_transfer (a : NativeDelay.Alphabet R R') {G : Set Label}
    (h : exteriorTest R G) : exteriorTest R' G := by
  intro W w z hz
  filter_upwards [h W w z hz,a {project z W}] with i u e
  filter_upwards [u,e] with N k c
  have v : fam R (project z W) i N = fam R' (project z W) i N :=
    c _ (Finset.mem_singleton_self _)
  intro γ U x
  have b := k γ U x
  simp only [Pi.sub_apply,Finsupp.sub_apply,Pi.smul_apply,Finsupp.smul_apply,family_at,v] at b ⊢
  exact b

theorem turn (p : Tendsto m atTop atTop) (G : Set Label) :
    exteriorTest (truncate R m) G ↔ exteriorTest R G := by
  have a := NativeDelay.alphabet_cut R p
  exact ⟨turn_transfer (reverse a),turn_transfer a⟩

end NativeWindow

#print axioms NativeWindow.turn_transfer
#print axioms NativeWindow.turn
