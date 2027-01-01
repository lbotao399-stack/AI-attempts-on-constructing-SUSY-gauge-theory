import NativeWindow.Return
import NativeWindow.Preserve
import FixedWords.Zero

/-! Recover the original bounds from any growing window, even with the derivative order independent of the filtration level. -/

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

def BoundedTests (B : Notes P.tr) (o : Ordered.Fields P) :=
  ∃ r s, ∀ d, ∀ᶠ i in atTop, AllAt B o r s d i

def AtWindow (B : Notes P.tr) (o : Ordered.Fields P) (p : Tendsto m atTop atTop) :=
  FixedWords.ContactN (P := program P m p) (notes B m) (fields o p) ∧
    ReflectionPositiveO ((fields o p).notes (notes B m))


theorem recover_orders (a : Respect B) (p : Tendsto m atTop atTop) (h : AtWindow B o p) :
    ∃ r s : Finset Label → ℕ → ℕ, ∀ d, ∀ᶠ i in atTop,
      AllAt B o (fun _ => r) (fun _ => s) d i := by
  have hh := h.1.massive
  change ContactIsLowerN B.G (truncate P.R m) (tiedScalar (truncate P.R m) (notes B m))
      (truncate o.R m) (scalar m o.z) at hh
  rw [cut_tied] at hh
  obtain ⟨r,t⟩ := needed p hh
  obtain ⟨s,u⟩ := needed (G := B.G) (R := B.R) (R' := atZero o.R0)
    (z := B.z) (z' := o.z0) p h.1.zero
  exact ⟨r,s,fun d => (t d).and ((u d).and (row_needed (D := o.notes B) p a h.2 d))⟩

theorem recover (a : Respect B) (p : Tendsto m atTop atTop) (h : AtWindow B o p) :
    BoundedTests B o := by
  obtain ⟨r,s,t⟩ := recover_orders a p h
  exact ⟨fun _ => r,fun _ => s,t⟩

theorem exact_test (a : Respect B) (k : ℕ) :
    BoundedTests B o ↔ ∃ m, ∃ r : Rising k m, AtWindow B o r.2.2 := by
  constructor
  · rintro ⟨r,s,h⟩
    obtain ⟨m,u,t⟩ := choose k h
    exact ⟨m,u,both t u.2.2 a,rows t u.2.2 a⟩
  · rintro ⟨m,r,h⟩
    exact recover a r.2.2 h

theorem one_order (a : Respect B) :
    BoundedTests B o ↔ ∃ r s : Finset Label → ℕ → ℕ,
      ∀ d, ∀ᶠ i in atTop, AllAt B o (fun _ => r) (fun _ => s) d i := by
  constructor
  · intro h
    obtain ⟨m,u,t⟩ := (exact_test a 6).mp h
    exact recover_orders a u.2.2 t
  · rintro ⟨r,s,t⟩
    exact ⟨fun _ => r,fun _ => s,t⟩

end NativeWindow

#print axioms NativeWindow.recover_orders
#print axioms NativeWindow.recover
#print axioms NativeWindow.exact_test
#print axioms NativeWindow.one_order
