import FirstPeriod.Common
import FirstPeriod.Progression

/-! Fill the finitely many early cutoffs only at the first volume. On the others use eventual bounds. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def Priced (S : Disk fam) (d : ℕ) (A : ℝ) (i N : ℕ) : Prop :=
  ∃ x ∈ fam.I, Real.exp (-(A*S.L (i*d)^4)) ≤ ‖S.FP (i*d) N x‖ ∧
    Real.exp (-(A*S.L (i*d)^4)) ≤ ‖S.F (i*d) N x‖

theorem volume_pow (lat : Lattices fam j l) (S : Disk fam) (i : ℕ) :
    S.L i ^ 4 = ((3 : ℝ)^i)^4 := by rw [Disk.L, lat.side]

theorem volume_ge_one (lat : Lattices fam j l) (S : Disk fam) (i : ℕ) : 1 ≤ S.L i ^ 4 := by
  rw [volume_pow lat]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem priced_of_point (lat : Lattices fam j l) (size : PartitionSize S)
    (tw : TwistBound S) {d : ℕ} (floor : PointFloor S d) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ N, Priced S d A 0 N) ∧ ∀ i, ∀ᶠ N in atTop, Priced S d A i N := by
  obtain ⟨a, high⟩ := floor
  have base (i : ℕ) := simultaneous size tw (Real.exp_pos _) (high i)
  obtain ⟨N₀, early⟩ := eventually_atTop.mp (base 0)
  have hlo : fam.lo ∈ fam.I := ⟨le_rfl, fam.lt.le⟩
  obtain ⟨c,hc,small⟩ := exists_pos_le (f := fun N => min ‖S.FP 0 N fam.lo‖ ‖S.F 0 N fam.lo‖)
    (fun N => lt_min (norm_pos_P hlo _ _) (norm_pos_A hlo _ _)) N₀
  let A := max (-Real.log c) (|a|+1)
  have pa : |a|+1 ≤ A := le_max_right _ _
  have ha : 0 ≤ A := by linarith [abs_nonneg a]
  have price (i N : ℕ) (q : ∃ x ∈ fam.I,
      Real.exp (-(a*S.L (i*d)^4))/2 ≤ ‖S.FP (i*d) N x‖ ∧
      Real.exp (-(a*S.L (i*d)^4))/2 ≤ ‖S.F (i*d) N x‖) : Priced S d A i N := by
    obtain ⟨x,hx,p,f⟩ := q
    have bound : Real.exp (-(A*S.L (i*d)^4)) ≤ Real.exp (-(a*S.L (i*d)^4))/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      apply le_trans (mul_le_mul_of_nonneg_left two (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      have t : a+1 ≤ A := by linarith [le_abs_self a]
      nlinarith [volume_ge_one lat S (i*d)]
    exact ⟨x, hx, bound.trans p, bound.trans f⟩
  refine ⟨A, ha, fun N => ?_, fun i => (base i).mono (price i)⟩
  rcases lt_or_ge N N₀ with h | h
  · refine ⟨fam.lo, hlo, ?_⟩
    rw [Nat.zero_mul, volume_pow lat, pow_zero, one_pow, mul_one]
    refine le_min_iff.mp (le_trans ?_ (small N h))
    rw [← Real.le_log_iff_exp_le hc]
    linarith [show -Real.log c ≤ A from le_max_left _ _]
  · exact price _ _ (early N h)

end FirstPeriod

#print axioms FirstPeriod.volume_pow
#print axioms FirstPeriod.volume_ge_one
#print axioms FirstPeriod.priced_of_point
