import XuGap.DampPower

/-!
# Two-sided damping, recovery and uniqueness
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable (D : H →L[ℂ] H) (k : ℕ)

def JointSpectrum.lower (k : ℕ) : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H :=
  ContinuousLinearMap.mulLeftRight ℂ _ (S.damp k) (S.damp k)

theorem JointSpectrum.lower_eq : S.lower k D = S.damp k * D * S.damp k := rfl

theorem JointSpectrum.lower_cost : ‖S.lower k D‖ ≤ ‖D‖ := by
  rw [lower_eq]
  have h := S.damp_cost k
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)))

theorem JointSpectrum.lower_restore (hc : 0 < c) :
    S.lower k (S.restore k D c) = compressed (S.cut c) D := by
  rw [lower_eq,restore_eq,← mul_assoc,← mul_assoc,damp_cancel _ _ hc,
    mul_assoc _ (S.powerCut _ _) _,power_cancel _ _ hc,compressed]

theorem JointSpectrum.restore_lower (hc : 0 < c) :
    S.restore k (S.lower k D) c = compressed (S.cut c) D := by
  rw [lower_eq,restore_eq,← mul_assoc,← mul_assoc,power_cancel _ _ hc,
    mul_assoc _ (S.damp _) _,damp_cancel _ _ hc,compressed]

theorem JointSpectrum.cut_inner (x y : H) :
    Tendsto (fun n : ℕ => ⟪x,compressed (S.cut n) D y⟫_ℂ) atTop (𝓝 ⟪x,D y⟫_ℂ) := by
  refine ((S.cut_tendsto x).inner ((D.continuous.tendsto y).comp
    (S.cut_tendsto y))).congr' (Eventually.of_forall fun n => ?_)
  exact (S.cut_band n).hermitian x (D (S.cut n y))

theorem JointSpectrum.restore_ext {U V : H →L[ℂ] H}
    (h : ∀ c : ℝ, 0 < c → S.restore k U c = S.restore k V c) : U = V := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  apply tendsto_nhds_unique (S.cut_inner U x y)
  refine (S.cut_inner V x y).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hc : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← S.lower_restore V k hc,← S.lower_restore U k hc,h _ hc]

#print axioms XuGap.JointSpectrum.lower_eq
#print axioms XuGap.JointSpectrum.lower_cost
#print axioms XuGap.JointSpectrum.lower_restore
#print axioms XuGap.JointSpectrum.restore_lower
#print axioms XuGap.JointSpectrum.cut_inner
#print axioms XuGap.JointSpectrum.restore_ext

end XuGap
