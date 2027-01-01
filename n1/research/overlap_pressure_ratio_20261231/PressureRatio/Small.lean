import PressureRatio.Area

/-! The tilted fraction on the complement of a fixed positive pressure band tends to zero uniformly. This uses divergence of the original volume. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {u : ℕ → ℝ}

theorem vol_top (lat : Lattices F j l) (S : Disk F) (hd : 0 < d) :
    Tendsto (vol S d) atTop atTop := by
  have h : Tendsto (fun i : ℕ => ((3 : ℝ)^4)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine (h.comp (strict_period hd).tendsto_atTop).congr fun i => ?_
  change ((3:ℝ)^4)^(i*d) = S.L (i*d)^4
  rw [volume_pow lat,← pow_mul,← pow_mul,Nat.mul_comm]

theorem off_band {a p t V ε δ : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 < t)
    (hd : 0 < δ) (w : -Real.log t ≤ ε/2 * V) (large : -Real.log δ ≤ ε/2 * V)
    (high : Real.exp (ε*V) * a < p) : a/(a+t*p) ≤ δ := by
  have e : 1 ≤ δ * t * Real.exp (ε*V) := by
    rw [← Real.exp_log hd,← Real.exp_log ht,← Real.exp_add,← Real.exp_add,
      Real.one_le_exp_iff]
    linarith
  apply (div_le_iff₀ (add_pos ha (mul_pos ht hp))).mpr
  have k := mul_le_mul_of_nonneg_right e ha.le
  have l := mul_le_mul_of_nonneg_left high.le (mul_pos hd ht).le
  linarith [mul_pos hd ha]

theorem uniform_off (lat : Lattices F j l) (hd : 0 < d) (w : Light (vol S d) u)
    {ε δ : ℝ} (p : 0 < ε) (k : 0 < δ) :
    ∀ᶠ i in atTop, ∀ N x, Real.exp (ε*vol S d i) * ZA F x (i*d) N < ZP F x (i*d) N →
      part F (u i) (i*d) N x ≤ δ := by
  have t := (vol_top lat S hd).const_mul_atTop (half_pos p)
  filter_upwards [w.fade.eventually (gt_mem_nhds (half_pos p)),t.eventually
    (eventually_ge_atTop (-Real.log δ))] with i b l
  intro N x a
  have v : 0 < vol S d i := zero_lt_one.trans_le (volume_ge_one lat S _)
  exact off_band (ZA_eq F x _ _).1 (magnetic_pos F x _ _) (w.pos i) k
    ((div_lt_iff₀ v).mp b).le l a

end PressureRatio

#print axioms PressureRatio.vol_top
#print axioms PressureRatio.off_band
#print axioms PressureRatio.uniform_off
