import Recovered.Upper

/-! An absolute comparison error consumes only its own patch margin. The vacuum error is charged once. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {θ : ℝ}

theorem robust (a : Exchange Y L T δ η) (c : θ < 1)
    (u : δ ≤ θ * pairPriceFloor t.pair) (v : η < vacuumPriceFloor S)
    (w : L.vac.compensated ≤ S.upper) :
    0 < (1-θ)*quotientBound S ∧ (1-θ)*quotientBound S ≤ L.quotient (3^p.j) := by
  have b : δ < pairPriceFloor t.pair :=
    u.trans_lt (mul_lt_of_lt_one_left (pair_price_positive _) c)
  have f : quotientBound S ≤ pairPriceFloor t.pair / S.upper :=
    price_le _ _ t.pair.terminal.chart
  refine ⟨mul_pos (sub_pos.mpr c) (price_positive _),
    (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr c.le)).trans ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (by linarith only [u] :
    (1-θ)*pairPriceFloor t.pair ≤ pairPriceFloor t.pair - δ) S.hu.le).trans
    (paid_ratio a b v w).2

theorem no_loss (a : Exchange Y L T 0 0) (h : VacuumTags T) :
    0 < quotientBound S ∧ quotientBound S ≤ L.quotient (3^p.j) := by
  simpa only [sub_zero,one_mul] using robust a (θ:=0) zero_lt_one
    (by rw [zero_mul]) (vacuum_price_positive _) (vacuum_ceiling h)

theorem half_margin (a : Exchange Y L T δ η)
    (u : δ ≤ pairPriceFloor t.pair / 2) (v : η < vacuumPriceFloor S) (h : VacuumTags T) :
    0 < quotientBound S / 2 ∧ quotientBound S / 2 ≤ L.quotient (3^p.j) := by
  have f := robust a (θ:=1/2) (by norm_num) (by linarith only [u]) v (vacuum_ceiling h)
  rw [show (1-1/2)*quotientBound S = quotientBound S/2 by ring] at f
  exact f

#print axioms XuGap.MagneticGrid.Recovered.robust
#print axioms XuGap.MagneticGrid.Recovered.no_loss
#print axioms XuGap.MagneticGrid.Recovered.half_margin

end XuGap.MagneticGrid.Recovered
end
