import PairObserver.Shift

/-! An absolute two-height estimate for every positive minor, even on the discarded set. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open Finset

def line (U : Config n) (H : Op n) (v w : Slot n → ℂ) (i : Bands U × Bands U) :=
  entry (native U) H (input v) (output w) i.1 i.2

def rough (m : ℝ) (I : Finset L) := (1+Real.sqrt (Fintype.card (↥I × Fin 2))) / m

include ha in
theorem Catalog.line_sum (I : Finset L) (hi : 0 < p I) (v w : Slot n → ℂ) :
    ∑ i, ‖line U (C.cell I) v w i‖ ≤ rowSize v * rowSize w * rough m I := by
  obtain ⟨s⟩ := C.old I hi
  have e := uniform_var (native U) (input v) (output w)
    (sea_commutes ha C.mass) C.mass C.mirror s.left
  rw [input_norm,output_norm] at e
  rw [Fintype.sum_prod_type,rough,← mul_div_assoc, le_div_iff₀ C.mass,mul_comm]
  exact e

include C in
theorem Catalog.rough_pos (I : Finset L) : 0 ≤ rough m I := by
  have h : 0 < m := C.mass
  unfold rough
  positivity

theorem diff_sum (H : Op n) (v w v' w' : Slot n → ℂ) :
    ∑ i, ‖line U H v w i - line U H v' w' i‖ = changeCost U H v w v' w' := by
  rw [Fintype.sum_prod_type]
  rfl

#print axioms PairObserver.line
#print axioms PairObserver.rough
#print axioms PairObserver.Catalog.line_sum
#print axioms PairObserver.Catalog.rough_pos
#print axioms PairObserver.diff_sum

end PairObserver
end
