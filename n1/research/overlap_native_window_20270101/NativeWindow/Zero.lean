import NativeWindow.Exact

/-! At zero mass a single contact family and the reflected matrices suffice. The same growth schedule gives both contact fields of the original structure. -/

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

def ZeroTests (B : Notes P.tr) (o : Ordered.Fields P) :=
  ∃ s, ∀ d, ∀ᶠ i in atTop, zeroAt B o s d i ∧ PositiveAt (o.notes B) d i

theorem zero_needed (h : BoundedTests B o) : ZeroTests B o := by
  obtain ⟨_,s,e⟩ := h
  exact ⟨s,fun d => (e d).mono fun _ a => a.2⟩

theorem zero_exact (a : Respect B) (z : LatticeOpen.Massless P B o) (k : ℕ) :
    ZeroTests B o ↔ ∃ m, ∃ r : Rising k m, AtWindow B o r.2.2 := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨m,u,h⟩ := choose k t
    refine ⟨m,u,FixedWords.contact_N (massless_data u.2.2 z) ?_,?_⟩
    · exact lowerN (m := m) (r := s) (R := B.R) (R' := atZero o.R0) (z := B.z) (z' := o.z0)
        a.1 (h.mono (R := zeroAt B o s) fun _ _ v => v.1)
    · exact positive (m := m) (D := o.notes B) a (h.top.mono fun _ b => b.2)
  · rintro ⟨m,r,h⟩
    exact zero_needed (recover a r.2.2 h)

theorem zero_eq (a : Respect B) (z : LatticeOpen.Massless P B o) :
    ZeroTests B o ↔ BoundedTests B o :=
  (zero_exact a z 6).trans (exact_test a 6).symm

end NativeWindow

#print axioms NativeWindow.zero_needed
#print axioms NativeWindow.zero_exact
#print axioms NativeWindow.zero_eq
