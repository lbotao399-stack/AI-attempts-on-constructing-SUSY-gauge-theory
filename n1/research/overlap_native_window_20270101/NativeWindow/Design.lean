import NativeWindow.Zero
import NativeWindow.Turn

/-! Independent designs for the two masses may use different coefficients and delays. The output uses a single period schedule and the original scalar projections. -/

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

open WeightTurn NativeDelay
variable {E F : Region} {J K : Columns} {S T : Renormalization P.tr}

theorem allow (a : Respect B) (h : BoundedTests B o) (k : ℕ)
    {Q : ℕ → ℕ → Prop} (q : ∀ d, ∀ᶠ i in atTop, Q d i) :
    ∃ m, ∃ u : Rising k m, AtWindow B o u.2.2 ∧ Before Q m := by
  obtain ⟨r,s,b⟩ := h
  obtain ⟨m,u,v⟩ := choose k fun d => (b d).and (q d)
  have t : Before (AllAt B o r s) m := v.mono fun _ _ g => g.1
  exact ⟨m,u,⟨both t u.2.2 a,rows t u.2.2 a⟩,v.mono fun _ _ g => g.2⟩

theorem designs (a : Respect B) (h : BoundedTests B o)
    (f : Implements o.R E J) (g : Implements S E J) (e : Release E)
    (x : Implements o.R0 F K) (y : Implements T F K) (u : Release F) :
    ∃ m, ∃ w : Rising 6 m, AtWindow B o w.2.2 ∧
      Together (truncate o.R m) (truncate S m) ∧ Together (truncate o.R0 m) (truncate T m) := by
  obtain ⟨r,s,t⟩ := h
  obtain ⟨m,w,b,j,l⟩ := two_windows 6 f g e x y u
    (Q := fun d i => ∀ v ≤ d, AllAt B o r s v i)
    (fun d => (eventually_all_finite (finite_Iic d)).mpr fun v _ => t v)
  have c : Before (AllAt B o r s) m := b
  exact ⟨m,w,⟨both c w.2.2 a,rows c w.2.2 a⟩,j,l⟩

theorem from_cells (p : Tendsto m atTop atTop) {W : Panels P.tr}
    (a : Slots o.R0 (cells W) (actual W)) (u : Active W) :
    NullTwist.exteriorTest (fields o p).R0 B.G :=
  (turn (R := o.R0) p B.G).mpr (((slots_iff.mp a).verified u).exterior B.G)

end NativeWindow

#print axioms NativeWindow.allow
#print axioms NativeWindow.designs
#print axioms NativeWindow.from_cells
