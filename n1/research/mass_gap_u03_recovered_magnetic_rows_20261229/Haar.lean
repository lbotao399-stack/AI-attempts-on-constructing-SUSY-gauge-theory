import Recovered.Readings

/-! The same microscopic columns, chain and compensation on both regions. -/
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

structure Exchange (Y : Readings t z g k) (L : Micro S) (T : Chain L.side S.n)
    (δ η : ℝ) where
  pair : Test (linkMeasure S.n) (region p S) Y.marked
    ((∫ U, atTerminal T (L.pair (3^p.j)) U ∂linkMeasure S.n)+δ)
  empty : Test (linkMeasure S.n) (ball S) Y.unmarked
    ((∫ U, atTerminal T L.vac U ∂linkMeasure S.n)+η)

theorem paired_receipt (a : Exchange Y L T δ η) :
    pairPriceFloor t.pair - δ ≤ (L.pair (3^p.j)).compensated ∧
    vacuumPriceFloor S - η ≤ L.vac.compensated := by
  have h := integrated_pair Y a.pair
  have v := integrated_empty Y a.empty
  rw [terminal_original] at h v
  exact ⟨sub_le_iff_le_add.mpr h,sub_le_iff_le_add.mpr v⟩

def exact_exchange (Y : Readings t z g k) (L : Micro S) (T : Chain L.side S.n)
    (m : ∀ᵐ U ∂(linkMeasure S.n).restrict (region p S),
      ∀ q : U ∈ region p S, Tendsto (Y.marked U q) atTop (𝓝 (atTerminal T (L.pair (3^p.j)) U)))
    (v : ∀ᵐ U ∂(linkMeasure S.n).restrict (ball S),
      ∀ h : U ∈ ball S, Tendsto (Y.unmarked U h) atTop (𝓝 (atTerminal T L.vac U))) :
    Exchange Y L T 0 0 :=
  ⟨by
    rw [add_zero]
    exact exact_test (terminal_integrable T _) (terminal_sign T _) m,
   by
    rw [add_zero]
    exact exact_test (terminal_integrable T _) (terminal_sign T _) v⟩

theorem paid_positive (a : Exchange Y L T δ η)
    (u : δ < pairPriceFloor t.pair) (v : η < vacuumPriceFloor S) :
    0 < L.vac.integral ∧ 0 < (L.pair (3^p.j)).integral := by
  have f (c : Column L) (w : 0 < c.compensated) : 0 < c.integral :=
    pos_of_mul_pos_right w (Real.exp_pos (-L.u)).le
  exact ⟨f _ ((sub_pos.mpr v).trans_le (paired_receipt a).2),
         f _ ((sub_pos.mpr u).trans_le (paired_receipt a).1)⟩

theorem paid_ratio (a : Exchange Y L T δ η)
    (u : δ < pairPriceFloor t.pair) (v : η < vacuumPriceFloor S)
    (h : L.vac.compensated ≤ B) :
    0 < (pairPriceFloor t.pair - δ)/B ∧
    (pairPriceFloor t.pair - δ)/B ≤ L.quotient (3^p.j) := by
  have w := (sub_pos.mpr v).trans_le (paired_receipt a).2
  rw [← micro_quotient]
  exact ⟨div_pos (sub_pos.mpr u) (w.trans_le h),
    (div_le_div_of_nonneg_left (sub_pos.mpr u).le w h).trans
      (div_le_div_of_nonneg_right (paired_receipt a).1 w.le)⟩

#print axioms XuGap.MagneticGrid.Recovered.Exchange
#print axioms XuGap.MagneticGrid.Recovered.paired_receipt
#print axioms XuGap.MagneticGrid.Recovered.exact_exchange
#print axioms XuGap.MagneticGrid.Recovered.paid_positive
#print axioms XuGap.MagneticGrid.Recovered.paid_ratio

end XuGap.MagneticGrid.Recovered
end
