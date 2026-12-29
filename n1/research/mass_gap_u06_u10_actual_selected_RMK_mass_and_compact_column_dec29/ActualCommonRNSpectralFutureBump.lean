import XuGap.ActualCommonRNSpectralCompactUnitSup
import XuGap.ScaledWaves
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
/-- Compact nonnegative tests detecting precisely the complement
of the actual original future cone. -/
def actualFutureBump (n:ℕ):C_c(FourMomentum,ℝ) where
  toContinuousMap:=⟨fun p=>actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1)),by fun_prop⟩
  hasCompactSupport':=by
    apply (actualCompactUnit n).hasCompactSupport.mul_right

theorem actualFutureBump_nonneg (n:ℕ) (p:FourMomentum):0≤actualFutureBump n p:=by
  change 0≤actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1))
  exact mul_nonneg (actualCompactUnit_pos n p) (le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))
theorem actualFutureBump_le (n:ℕ) (p:FourMomentum):actualFutureBump n p≤1:=by
  change actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1))≤1
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (actualCompactUnit_pos n p)).trans (by simpa using actualCompactUnit_le n p)
theorem actualFutureBump_zero (n:ℕ) (p:FourMomentum) (hp:‖p.2‖≤p.1):actualFutureBump n p=0:=by
  change actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1))=0
  rw [max_eq_left (by linarith),mul_zero,min_eq_right (by norm_num),mul_zero]
theorem actualFutureBump_eventual (p:FourMomentum) (hp:p.1<‖p.2‖):
    ∀ᶠ n in atTop,actualFutureBump n p=1:=by
  have h:0<‖p.2‖-p.1:=sub_pos.mpr hp
  filter_upwards [actualCompactUnit_eventual p,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(‖p.2‖-p.1)))] with n hc hn
  change actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1))=1
  rw [hc,max_eq_right h.le,min_eq_left ((div_le_iff₀ h).mp hn),mul_one]
theorem actualFutureBump_mono:Monotone fun n p=>ENNReal.ofReal (actualFutureBump n p):=by
  intro n m h p
  apply ENNReal.ofReal_le_ofReal
  change actualCompactUnit n p*min 1 ((n:ℝ)*max 0 (‖p.2‖-p.1))≤actualCompactUnit m p*min 1 ((m:ℝ)*max 0 (‖p.2‖-p.1))
  have hnm:(n:ℝ)≤m:=by exact_mod_cast h
  exact mul_le_mul (actualCompactUnit_mono h p) (min_le_min_left _ (mul_le_mul_of_nonneg_right hnm (le_max_left _ _)))
    (le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))) (actualCompactUnit_pos _ _)

theorem actualFutureBump_sup (p:FourMomentum):
    (⨆ n,ENNReal.ofReal (actualFutureBump n p))=if p.1<‖p.2‖ then 1 else 0:=by
  split
  · rename_i hp
    apply le_antisymm
    · exact iSup_le fun n=>by simpa using ENNReal.ofReal_le_ofReal (actualFutureBump_le n p)
    · obtain ⟨n,hn⟩:∃ n,actualFutureBump n p=1:=(actualFutureBump_eventual p hp).exists
      exact (show (1:ENNReal)=ENNReal.ofReal (actualFutureBump n p) by simp [hn]).le.trans
        (le_iSup (fun n:ℕ=>ENNReal.ofReal (actualFutureBump n p)) n)
  · rename_i hp
    simp_rw [actualFutureBump_zero _ p (le_of_not_gt hp),ENNReal.ofReal_zero,iSup_const]

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
theorem actualFutureBump_original_zero (n:ℕ):
    S.read (actualCompactRealSymbol (actualFutureBump n))=0:=by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact S.future_cost (actualCompactRealSymbol_bounded _) (by norm_num)
    (fun p hp=>by simp [actualCompactRealSymbol,actualFutureBump_zero n p hp])
#print axioms XuGap.actualFutureBump_sup
#print axioms XuGap.actualFutureBump_mono
#print axioms XuGap.actualFutureBump_original_zero
end XuGap
