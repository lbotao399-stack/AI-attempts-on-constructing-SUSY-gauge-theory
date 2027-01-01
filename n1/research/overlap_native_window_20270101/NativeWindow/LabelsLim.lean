import NativeWindow.Fixed

/-! A period-dependent label with a finite expansion is eventually fixed uniformly in its coefficients. No convergence rate is needed. -/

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
theorem labels (p : Tendsto m atTop atTop) (v : Label) (W : Fin n → Label) :
    ∀ᶠ i in atTop, ∀ c : Fin n → ℂ, window (m i) (v + ∑ j, c j • W j) = v + ∑ j, c j • W j := by
  have a : ∀ᶠ i in atTop, ∀ j, window (m i) (W j) = W j :=
    eventually_all.mpr fun j => stay p (W j)
  filter_upwards [stay p v,a] with i e t
  intro c
  simp only [map_add,map_sum,map_smul,e,t]

theorem family_fixed (p : Tendsto m atTop atTop) {U : ℕ → Label} (h : Energy.LabelLim U v) :
    ∀ᶠ i in atTop, window (m i) (U i) = U i := by
  obtain ⟨_,W,c,_,t⟩ := h
  filter_upwards [labels p v W] with i a
  rw [t i]
  exact a (c i)

end NativeWindow

#print axioms NativeWindow.labels
#print axioms NativeWindow.family_fixed
