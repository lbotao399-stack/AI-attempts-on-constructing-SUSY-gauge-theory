import CommonRing.FixedRoster
import XuGap.NativeGWActualPair9OrderedSharedHistory947

/-! Fix the original compensated pair and vacuum on the same base history. Recover a uniform flat-patch floor together with the magnetic margin. -/
noncomputable section
open Filter Topology Set MeasureTheory
open XuGap.NativeGWActualPair9OrderedFixedSource947
open XuGap.NativeGWActualPair9OrderedSharedHistory947 XuGap.NativePairActualVacuumSource947
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 2000000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}

structure MarkedHistory (V : SeparatedVariation S ξ) where
  D : Type
  N : Type
  l : Filter D
  live : NeBot l
  k : D → Filter N
  hk : ∀ p, NeBot (k p)
  X : Type
  [top : TopologicalSpace X]
  [ms : MeasurableSpace X]
  I : Type
  [fi : Fintype I]
  P : Type
  Q : Type
  [fp : Fintype P]
  [dp : DecidableEq P]
  [fq : Fintype Q]
  [dq : DecidableEq Q]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  [openPos : Measure.IsOpenPosMeasure μ]
  A : Set X
  n : ℕ
  [ne : NeZero n]
  roster : ActualPair9FixedRoster μ A n I
  Aflat : Set X
  hflat : MeasurableSet Aflat
  opened : IsOpen Aflat
  neflat : Aflat.Nonempty
  Cv : ℝ
  cv : ℝ
  hc : 0 < cv
  Ω : D → N → Type
  [history : ∀ p j, MeasurableSpace (Ω p j)]
  steps : D → N → ℕ
  Z : D → N → ℝ
  u : D → N → ℝ
  num : I → D → N → ℝ
  shared : ∀ᶠ p in l, ∀ᶠ j in k p,
    Nonempty (ActualPair9SharedRawSourceAt roster Aflat Cv cv (steps p j) P Q (Ω p j)
      (fun i => Real.exp (-(u p j))*num i p j) (Real.exp (-(u p j))*Z p j))
  d : ℝ
  hd : 0 < d
  fMass : I → ℝ
  gMass : I → ℝ
  hf : ∀ i, 0 ≤ fMass i
  hg : ∀ i, 0 ≤ gMass i
  F : E →ₗ[ℂ] ℂ
  rows : PeriodicRows l k (fun p j => Real.exp (-(u p j))*Z p j) F (LinearMap.range S.variation)
  upper : RosterComparison Z u num V F rows (∑ i, d^8*fMass i*gMass i)

attribute [local instance] MarkedHistory.top MarkedHistory.ms MarkedHistory.fi MarkedHistory.fp
    MarkedHistory.dp MarkedHistory.fq MarkedHistory.dq MarkedHistory.prob MarkedHistory.openPos
    MarkedHistory.ne MarkedHistory.history MarkedHistory.live
variable {V : SeparatedVariation S ξ} (T : MarkedHistory V)

def MarkedHistory.weight : ℝ := ∑ i, T.d^8*T.fMass i*T.gMass i

def MarkedHistory.margin : ℝ := T.roster.lowerMargin / (vacuumCeiling T.Cv T.roster.x T.n * T.weight)

theorem MarkedHistory.positive :
    0 < T.weight ∧ 0 < T.margin ∧ T.margin ≤ ξ.re ∧ 0 < ξ.re := by
  let c := vacuumFloor T.Cv T.roster.x T.cv T.n * T.μ.real T.Aflat
  have hc : 0 < c := mul_pos (vacuumFloor_pos _ _ _ _ T.hc)
    (ENNReal.toReal_pos (T.opened.measure_ne_zero T.μ T.neflat) (measure_ne_top T.μ _))
  have bound : ∀ᶠ p in T.l, ∀ᶠ j in T.k p,
      c ≤ Real.exp (-(T.u p j))*T.Z p j ∧
      Real.exp (-(T.u p j))*T.Z p j ≤ vacuumCeiling T.Cv T.roster.x T.n ∧
      T.roster.lowerMargin ≤ ∑ i, Real.exp (-(T.u p j))*T.num i p j := by
    filter_upwards [T.shared] with p hp
    filter_upwards [hp] with j hj
    obtain ⟨B⟩ := hj
    exact ⟨(vacuum_patch_floor T.hflat T.opened T.neflat T.hc B.vacuum).2,
      (ActualPairVacuumSource.bounds T.hflat T.opened T.neflat T.hc B.vacuum).2,
      ActualPair9CutoffSource.lower T.roster B.marked⟩
  have hw : 0 ≤ T.weight := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (pow_nonneg T.hd.le _) (T.hf i)) (T.hg i)
  have hC : 0 < vacuumCeiling T.Cv T.roster.x T.n := Real.exp_pos _
  have h := fixed_roster_lower T.hk T.Z T.u T.num hC T.roster.lowerMargin_pos hw hc V T.F
    T.rows bound T.upper
  exact ⟨h.1,div_pos T.roster.lowerMargin_pos (mul_pos hC h.1),h.2⟩

#print axioms XuGap.NativeSchwartz.MarkedHistory
#print axioms XuGap.NativeSchwartz.MarkedHistory.weight
#print axioms XuGap.NativeSchwartz.MarkedHistory.margin
#print axioms XuGap.NativeSchwartz.MarkedHistory.positive
end XuGap.NativeSchwartz
