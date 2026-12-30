import Regularity.PeriodicCap
import PairOpen

/-!
# Uniform separation of small translated caps away from the periodic diagonal
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {a b : Vec} {δ : ℝ}

theorem distinct_caps (h : (a,b) ∈ offPeriods) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
    ∀ δ : ℝ, 0 < δ → δ < r →
      tsupport (cap a δ) ×ˢ tsupport (cap b δ) ⊆ offPeriods := by
  obtain ⟨ε,p,q⟩ := Metric.isOpen_iff.mp period_open _ h
  refine ⟨min ε (1/2),lt_min p (by norm_num),min_le_right _ _,?_⟩
  intro δ d t
  obtain ⟨e,v⟩ := lt_min_iff.mp t
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨i,k⟩ := cap_support d v hx
  obtain ⟨j,l⟩ := cap_support d v hy
  apply distinct_lift (-i) (-j)
  apply q
  rw [Metric.mem_ball,Prod.dist_eq]
  exact (max_le (lift_near k d.le) (lift_near l d.le)).trans_lt e

theorem short_caps (h : (a,b) ∈ offPeriods) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      δ < 1/2 ∧ ContDiff ℝ ∞ (cap a δ) ∧ ContDiff ℝ ∞ (cap b δ) ∧
      isPeriodic (cap a δ) ∧ isPeriodic (cap b δ) ∧
      (∀ x, 0 ≤ cap a δ x) ∧ (∀ x, 0 ≤ cap b δ x) ∧
      cap a δ a = 1 ∧ cap b δ b = 1 ∧
      tsupport (cap a δ) ×ˢ tsupport (cap b δ) ⊆ offPeriods := by
  obtain ⟨r,p,x,t⟩ := distinct_caps h
  exact ⟨r,p,fun δ d k => ⟨k.trans_le x,cap_smooth _ _,cap_smooth _ _,
    cap_periodic _ _,cap_periodic _ _,fun _ => (cap_bounds _ _ _).1,
    fun _ => (cap_bounds _ _ _).1,cap_plateau d (by rw [dist_self];positivity),
    cap_plateau d (by rw [dist_self];positivity),t δ d k⟩⟩

#print axioms XuGap.MagneticGrid.Regularity.distinct_caps
#print axioms XuGap.MagneticGrid.Regularity.short_caps

end XuGap.MagneticGrid.Regularity
