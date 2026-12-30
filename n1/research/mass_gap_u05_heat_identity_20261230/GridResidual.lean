import ThermalWords.VacuumRatio

/-! Relative approximation of the original matrix by the difference between the positive heat grid and the integrated insertions. No entry size is assumed. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

def responseGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (β' u : ℝ) (d : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => localInsertion (tr.β i N) β' u d (packet D i N μ (W x) (W y))

def covers (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (r u : ℝ) (d : ℕ) : Prop :=
  resolves (tr.β i N) (r*‖denominatorA tr i N‖) u d
    (1 : Config (tr.size i N) → Obs (tr.size i N)) ∧
  ∀ x y, resolves (tr.β i N) (r*‖denominatorA tr i N‖) u d
    (packet D i N μ (W x) (W y))

theorem covers_grid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (r : ℝ) :
    ∀ᶠ u in atTop, ∀ᶠ d in atTop, covers D i N μ W r u d := by
  let P (a : Option (Fin k × Fin k)) : Config (tr.size i N) → Obs (tr.size i N) :=
    match a with
    | none => 1
    | some (x,y) => packet D i N μ (W x) (W y)
  filter_upwards [common_resolution P (tr.β i N) (r*‖denominatorA tr i N‖)] with u hu
  exact hu.mono fun _ h => ⟨h none,fun x y => h (some (x,y))⟩

theorem grid_error (hn : EvenBox (tr.size i N)) (h : covers D i N μ W r u d)
    (hr : 0 < r) (β' : ℝ) (x y : Fin k) :
    ‖shiftMatrix D i N μ W x y - vacuumRatio tr i N β' u d *
      (meanGrid D i N μ W β' u x y - responseGrid D i N μ W β' u d x y)‖ ≤ r := by
  have g := packet_good D i N μ (W x) (W y)
  have e := (near_resolution hn g β'
    (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))) (h.2 x y)).1
  change ‖rawMatrix D i N μ W x y / denominatorA tr i N - _‖ ≤ _
  rw [original_entry,meanGrid,responseGrid,local_integral hn g,sub_sub_cancel,
    vacuumRatio,div_mul_div_comm,mul_comm _ (nearRead _ _ _ _ (packet _ _ _ _ _ _)),
    mul_div_mul_right _ _ (near_ne hn _ _ _ _),← sub_div,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N)),norm_sub_rev]
  exact e

#print axioms ThermalWords.responseGrid
#print axioms ThermalWords.covers
#print axioms ThermalWords.covers_grid
#print axioms ThermalWords.grid_error

end ThermalWords
end
