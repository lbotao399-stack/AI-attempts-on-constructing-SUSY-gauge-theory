import PressureRatio.Toll

/-! Match only the original bare ratio. The auxiliary ratio changes and incurs the new log price. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem price_formula (g : Input X u) (i N : ℕ) {x : ℝ} (h : x ∈ Icc X.lo X.hi) :
    depth (panel X u) i N x * X.V i =
      Real.log (VacuumShare.damp (u i * X.rat i N x) + (offset X i N + 1)) -
      Real.log (VacuumShare.damp (u i * X.rat i N x) + offset X i N) := by
  change depth (row X (u i)) i N x * (row X (u i)).V i = _
  rw [real_depth_formula (at_row g i) i N h, div_mul_cancel₀ _ (real_vpos (at_row g i) i).ne']
  rfl

theorem price_move (g : Input X u) (i N : ℕ) {x y : ℝ}
    (hx : x ∈ Icc X.lo X.hi) (hy : y ∈ Icc X.lo X.hi)
    (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re) :
    depth (panel X u) (i+X.k) N x * X.V (i+X.k) ≤
      depth (panel X u) i (N+X.K) y * X.V i - Real.log (u (i+X.k)) := by
  have same : X.rat (i+X.k) N x = X.rat i (N+X.K) y := by
    rw [Model.rat,Model.rat,eq,g.raw.same]
  rw [price_formula g _ _ hx,price_formula g _ _ hy,same,offset_move]
  exact damp_price (g.wt.pos i) (g.wt.pos _) (g.wt.small _) (g.wt.small _)
    (raw_nonneg i (N+X.K) g.raw hy) (offset_pos X i (N+X.K))

theorem cost_move (g : Input X u) (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X.lo X.hi) (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re)
    (p : 0 ≤ depth (panel X u) i (N+X.K) y) :
    2 * depth (panel X u) (i+X.k) N x ≤ depth (panel X u) i (N+X.K) y +
      2 * (-Real.log (u (i+X.k)) / X.V (i+X.k)) := by
  have v := zero_lt_one.trans_le (g.raw.volume_one (i+X.k))
  apply le_of_mul_le_mul_right _ v
  rw [add_mul, mul_assoc 2 (-_ / _), div_mul_cancel₀ _ v.ne']
  linarith [price_move g i N hx hy eq, mul_le_mul_of_nonneg_left (g.raw.volume_step i) p]

end PressureRatio

#print axioms PressureRatio.price_formula
#print axioms PressureRatio.price_move
#print axioms PressureRatio.cost_move
