import NativeStages.Limits

/-! Bring the limits on A and P back before invoking the Ward, short distance and equal expansion hypotheses. The same pair of limit functionals is used throughout. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open LatticeDag.Xi

theorem expansion (p : Tendsto m atTop atTop) (h : RingSplit.ExpansionBound P) :
    RingSplit.ExpansionBound (program P m p) := by
  intro s r z q e ω a b t
  exact h (old P p s) r z q e ω a b (limitA (P := P) (p := p) (s := s) a t)

theorem stress (p : Tendsto m atTop atTop) (h : WardLabels.StressWard P) :
    WardLabels.StressWard (program P m p) := by
  intro s r z q e ω a b t
  exact h (old P p s) r z q e ω a b (limitA (P := P) (p := p) (s := s) a t)

theorem same_expansion (p : Tendsto m atTop atTop) (h : SameExpansion X) :
    SameExpansion (auxiliary X p) := by
  intro s q e ω ν z r a b u v
  exact h (old P p s) q e ω ν z r a b
    (limitZero (X := X) (p := p) (s := s) a u) (limitP (X := X) (p := p) (s := s) a v)

end NativeStages

#print axioms NativeStages.expansion
#print axioms NativeStages.stress
#print axioms NativeStages.same_expansion
