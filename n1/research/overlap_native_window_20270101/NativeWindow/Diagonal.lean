import NativeWindow.Bridge
import NativeWindow.Positive

/-! Choose one increasing family of allowed label spaces across several independent estimates. -/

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

def Before (Q : ℕ → ℕ → Prop) (m : ℕ → ℕ) :=
  ∀ᶠ i in atTop, ∀ j ≤ m i, Q j i

theorem choose (k : ℕ) {Q : ℕ → ℕ → Prop} (h : ∀ d, ∀ᶠ i in atTop, Q d i) :
    ∃ m, Rising k m ∧ Before Q m := by
  apply NativeDelay.staircase (P := fun d i => ∀ j ≤ d, Q j i)
  intro d
  exact (eventually_all_finite (finite_Iic d)).mpr fun j _ => h j

theorem Before.mono {Q R : ℕ → ℕ → Prop} (h : Before Q m)
    (f : ∀ d i, Q d i → R d i) : Before R m :=
  Filter.Eventually.mono h fun i a j k => f j i (a j k)

theorem Before.top {Q : ℕ → ℕ → Prop} (h : Before Q m) :
    ∀ᶠ i in atTop, Q (m i) i := Filter.Eventually.mono h fun _ p => p _ le_rfl

theorem Before.spec {Q : ℕ → ℕ → Prop} (h : Before Q m)
    (p : Tendsto m atTop atTop) (d : ℕ) : ∀ᶠ i in atTop, Q d i := by
  filter_upwards [h,p.eventually (eventually_ge_atTop d)] with i a t
  exact a d t

theorem possible (Q : ℕ → ℕ → Prop) (k : ℕ) :
    (∃ m, Rising k m ∧ Before Q m) ↔ ∀ d, ∀ᶠ i in atTop, Q d i :=
  ⟨fun ⟨_,r,t⟩ => t.spec r.2.2,choose k⟩

end NativeWindow

#print axioms NativeWindow.choose
#print axioms NativeWindow.Before.mono
#print axioms NativeWindow.Before.top
#print axioms NativeWindow.Before.spec
#print axioms NativeWindow.possible
