import MassBridge.SharpForm

/-! An eventual power floor on the bare mass suffices. No bound on a ratio of different sea partitions enters this condition. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}

structure Window (tr : Trajectory) (M : ℕ → ℝ) : Prop where
  mass : ∀ᶠ N in atTop, 0 < M N ∧ M N ≤ 1
  inverse : Grows tr (fun N => (M N)⁻¹)

def Floor (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ j : ℕ, ∀ᶠ N in atTop, tr.a N^j ≤ tr.m i N

theorem physical_small (tr : Trajectory) (i : ℕ) :
    Tendsto (fun N => tr.m i N / tr.a N) atTop (𝓝 0) := by
  simpa only [pow_zero,mul_one] using tr.m_lim i 0

theorem bare_small (tr : Trajectory) (i : ℕ) :
    Tendsto (tr.m i) atTop (𝓝 0) := by
  have h := (physical_small tr i).mul tr.a_lim
  simpa only [div_mul_cancel₀ _ (tr.a_pos _).ne',zero_mul] using h

theorem Floor.band (f : Floor tr i) : ∀ᶠ N in atTop, 0 < tr.m i N ∧ tr.m i N < 1 := by
  obtain ⟨j,e⟩ := f
  filter_upwards [e,(bare_small tr i).eventually (gt_mem_nhds zero_lt_one)] with N p b
  exact ⟨(pow_pos (tr.a_pos N) j).trans_le p,b⟩

theorem Floor.window (f : Floor tr i) : Window tr (tr.m i) := by
  have h := f.band
  obtain ⟨k,e⟩ := f
  refine ⟨h.mono fun N p => ⟨p.1,p.2.le⟩,k,?_⟩
  filter_upwards [h,e] with N b a
  rw [abs_of_pos (inv_pos.mpr b.1),scale,inv_pow]
  exact (inv_le_inv₀ b.1 (pow_pos (tr.a_pos _) k)).mpr a

theorem Window.root (h : Window tr M) : Grows tr (fun N => (Real.sqrt (M N))⁻¹) := by
  apply h.inverse.mono
  filter_upwards [h.mass] with N e
  have g := Real.sqrt_pos.mpr e.1
  refine ⟨by positivity,(inv_le_inv₀ g e.1).mpr ?_⟩
  exact Real.le_sqrt_of_sq_le (by nlinarith [e.1,e.2])

#print axioms MassBridge.Window
#print axioms MassBridge.Floor
#print axioms MassBridge.physical_small
#print axioms MassBridge.bare_small
#print axioms MassBridge.Floor.band
#print axioms MassBridge.Floor.window
#print axioms MassBridge.Window.root

end MassBridge
end
