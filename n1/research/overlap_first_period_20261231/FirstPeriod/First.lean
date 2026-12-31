import MagneticVacuum.Strict
import SlopeSelection.Magnetic

/-! Non-collapse is tested at period index zero, on the original scalar normalization. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

/-- A subsequence of cutoffs must not annihilate every fixed real coupling on the
first volume. This does not specify a fixed coupling with a uniform positive floor. -/
def Noncollapse (S : Disk fam) : Prop :=
  ¬ ∃ c : ℕ → ℕ, StrictMono c ∧
      ∀ x ∈ fam.I, Tendsto (fun n => ‖S.FP 0 (c n) x‖) atTop (𝓝 0)

theorem magnetic_pos (fam : CouplingFamily) (x : ℝ) (i N : ℕ) : 0 < ZP fam x i N :=
  MagneticVacuum.vacuum_pos ((fam.tr x).lattice i N) _

theorem norm_pos_P {x : ℝ} (hx : x ∈ fam.I) (i N : ℕ) : 0 < ‖S.FP i N x‖ := by
  rw [norm_FP hx]
  exact mul_pos (Real.exp_pos _) (magnetic_pos _ _ _ _)

theorem norm_pos_A {x : ℝ} (hx : x ∈ fam.I) (i N : ℕ) : 0 < ‖S.F i N x‖ := by
  rw [norm_F hx]
  exact mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1

theorem noncollapse_of_one {x : ℝ} (hx : x ∈ fam.I) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ N in atTop, b ≤ ‖S.FP 0 N x‖) : Noncollapse S := by
  rintro ⟨c,hc,low⟩
  exact (not_le.mpr hb) (ge_of_tendsto (low x hx) (hc.tendsto_atTop.eventually h))

theorem noncollapse_of_small {k : ℕ} (hk : 0 < k) (h : SmallBoxes S k) :
    Noncollapse S := by
  obtain ⟨A,hA⟩ := h
  have hlo : fam.lo ∈ fam.I := ⟨le_rfl, fam.lt.le⟩
  refine noncollapse_of_one hlo (Real.exp_pos (-A)) (Eventually.of_forall fun N => ?_)
  rw [norm_FP hlo]
  exact hA _ hk _ _ hlo

end FirstPeriod

#print axioms FirstPeriod.magnetic_pos
#print axioms FirstPeriod.norm_pos_P
#print axioms FirstPeriod.norm_pos_A
#print axioms FirstPeriod.noncollapse_of_one
#print axioms FirstPeriod.noncollapse_of_small
