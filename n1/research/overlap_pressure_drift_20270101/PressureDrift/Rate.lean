import PressureDrift.Slope

/-! Use the real secant interval of the same family. Both constants precede the lattice and cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem raw_identity (F : CouplingFamily) (x : ℝ) (i N : ℕ) :
    ratio ((F.tr x).size i N) ((F.tr x).β i N) = ZP F x i N / ZA F x i N := by
  rw [(ZA_eq F x i N).2]
  rfl

theorem secant_rate (size : PartitionSize S) :
    ∃ a > 0, ∃ b > 0, ∀ d i N, ∀ x ∈ Ioo F.lo F.hi, ∃ v ∈ Icc a b,
      velocityAt S d i N x = v * energy (F.tr x) (i*d) N := by
  obtain ⟨c,t,B,h⟩ := F.rate
  let D := 4 * Real.pi^2 / 3
  have p : 0 < D := by unfold D; positivity
  refine ⟨c*D,mul_pos t p,max 1 B*D,mul_pos (by positivity) p,?_⟩
  intro d i N x hx
  let m := i*d
  let β (y : ℝ) := (F.tr y).β m N
  let q := ratio ((F.tr x).size m N)
  let f (s : ℝ) := -Real.log (q s) / vol S d i
  have w : 0 < q (β x) := by
    change 0 < ratio ((F.tr x).size m N) ((F.tr x).β m N)
    rw [raw_identity]
    exact div_pos (magnetic_pos F x m N) (ZA_eq F x m N).1
  have f' := (((physical_smooth F x m N).hasDerivAt.log w.ne').neg).div_const (vol S d i)
  have hq : HasDerivAt (fun y => f (β y)) (velocityAt S d i N x) x := by
    apply (rising size d i N hx).congr_of_eventuallyEq
    refine Eventually.of_forall fun y => ?_
    dsimp only [f,q,β,diff]
    rw [ratio_congr (size_common F x y m N),raw_identity,neg_div]
  have r (y : ℝ) (hy : y ∈ Ioc x F.hi) :
      c*(y-x) ≤ β y - β x ∧ β y - β x ≤ max 1 B*(y-x) := by
    obtain ⟨l,k⟩ := h m N x (Ioo_subset_Icc_self hx) y ⟨hx.1.le.trans hy.1.le,hy.2⟩ hy.1.le
    exact ⟨l,k.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr hy.1.le))⟩
  obtain ⟨v,hv,u⟩ := secant (q := f) t hx.2 r f'.differentiableAt hq
  refine ⟨v*D,⟨mul_le_mul_of_nonneg_right hv.1 p.le,mul_le_mul_of_nonneg_right hv.2 p.le⟩,?_⟩
  have der : deriv f (β x) = -(deriv q (β x) / q (β x)) / vol S d i := f'.deriv
  rw [u,der,energy,logDeriv_apply,F.side_common x F.lo]
  have cp : D * (3 / (4 * Real.pi ^ 2)) = 1 := by
    unfold D
    field_simp [Real.pi_ne_zero]
  unfold q β m vol Disk.L
  conv_lhs => rw [← one_mul (v * _),← cp]
  ring

end PressureDrift

#print axioms PressureDrift.raw_identity
#print axioms PressureDrift.secant_rate
