import Recovered.Subsets

/-! The paid fraction of the magnetic patch survives division by the one true vacuum integral. -/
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
variable {ρ σ θ : ℝ}

theorem finite_ratio (c : Compared t z g k L T ρ σ δ η)
    (u : δ < ρ * pairPriceFloor t.pair) (v : η < σ * vacuumPriceFloor S)
    (b : L.vac.compensated ≤ B) :
    0 < L.vac.integral ∧ 0 < (L.pair (3^p.j)).integral ∧
    0 < (ρ * pairPriceFloor t.pair - δ)/B ∧
    (ρ * pairPriceFloor t.pair - δ)/B ≤ L.quotient (3^p.j) := by
  have d := (sub_pos.mpr v).trans_le (fraction_vacuum c)
  have f (C : Column L) (w : 0 < C.compensated) : 0 < C.integral :=
    pos_of_mul_pos_right w (Real.exp_pos (-L.u)).le
  rw [← micro_quotient]
  exact ⟨f _ d,f _ ((sub_pos.mpr u).trans_le (fraction_pair c)),
    div_pos (sub_pos.mpr u) (d.trans_le b),
    (div_le_div_of_nonneg_left (sub_pos.mpr u).le d b).trans
      (div_le_div_of_nonneg_right (fraction_pair c) d.le)⟩

theorem retained_fraction (c : Compared t z g k L T ρ σ δ η)
    (h : θ < ρ) (u : δ ≤ θ * pairPriceFloor t.pair) (v : η < σ * vacuumPriceFloor S)
    (b : L.vac.compensated ≤ S.upper) :
    0 < (ρ-θ)*quotientBound S ∧ (ρ-θ)*quotientBound S ≤ L.quotient (3^p.j) := by
  have j := u.trans_lt (mul_lt_mul_of_pos_right h (pair_price_positive _))
  have f : quotientBound S ≤ pairPriceFloor t.pair / S.upper :=
    price_le _ _ t.pair.terminal.chart
  refine ⟨mul_pos (sub_pos.mpr h) (price_positive _),
    (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr h.le)).trans ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (by linarith only [u] :
    (ρ-θ)*pairPriceFloor t.pair ≤ ρ*pairPriceFloor t.pair - δ) S.hu.le).trans
      (finite_ratio c j v b).2.2.2

theorem full_price (c : Compared t z g k L T 1 1 0 0) (e : VacuumTags T) :
    0 < quotientBound S ∧ quotientBound S ≤ L.quotient (3^p.j) := by
  simpa only [sub_zero,one_mul] using
    retained_fraction c (θ:=0) zero_lt_one (by rw [zero_mul])
      (by rw [one_mul]; exact vacuum_price_positive _) (vacuum_ceiling e)

#print axioms XuGap.MagneticGrid.Recovered.finite_ratio
#print axioms XuGap.MagneticGrid.Recovered.retained_fraction
#print axioms XuGap.MagneticGrid.Recovered.full_price

end XuGap.MagneticGrid.Recovered
end
