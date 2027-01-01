import NativeWindow.Fixed
import MagneticVacuum.Signal
import PeriodicTests.Readings

/-! The periodic scalar, torus, magnetic normalizer and subtracted A vacuum are kept on the very same trajectory. -/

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
theorem magnetic_correlation (X : LatticeGap.Xi.Auxiliary P) (p : Tendsto m atTop atTop)
    (i N : ℕ) (w : BoundsSplit.Word) :
    (auxiliary X p).corr i N w = X.corr i N (cut (m i) w) := by
  unfold LatticeGap.Xi.Auxiliary.corr cut
  apply congrArg (LatticeGap.Magnetic.expect (P.tr.β i N) 0)
  funext U
  rw [List.map_map]
  rfl

theorem signal (X : LatticeGap.Xi.Auxiliary P) (p : Tendsto m atTop atTop) :
    MagneticVacuum.Signal (auxiliary X p) ↔ MagneticVacuum.Signal X := Iff.rfl

theorem periodic (X : LatticeGap.Xi.Auxiliary P) (p : Tendsto m atTop atTop) :
    PeriodicTests.Pointwise (auxiliary X p) ↔ PeriodicTests.Pointwise X := by
  constructor
  · intro h l e
    obtain ⟨M,c⟩ := h l e
    refine ⟨M,?_⟩
    filter_upwards [c,list_fixed p l] with i a b
    filter_upwards [a] with N u
    rw [magnetic_correlation,b] at u
    exact u
  · intro h l e
    obtain ⟨M,c⟩ := h l e
    refine ⟨M,?_⟩
    filter_upwards [c,list_fixed p l] with i a b
    filter_upwards [a] with N u
    rw [magnetic_correlation,b]
    exact u

end NativeWindow

#print axioms NativeWindow.magnetic_correlation
#print axioms NativeWindow.signal
#print axioms NativeWindow.periodic
