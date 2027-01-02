import ExactContacts.SlotProjector
import ExactContacts.FrameNorm
import LatticeDag.PeriodicAlgebra

/-!
# Uniform polynomial approximation of the actual magnetic overlap on gauge support
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
open XuGap.ActualU2PfaffianBinomial XuGap.ActualU1SignScalarU01

def truncated (d : ℕ) (U : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * LinkVolume.finiteSign (Magnetic.wilsonH U) d)

theorem continuous_cut (d : ℕ) : Continuous (truncated (n:=n) d) := by
  have a := LatticeDag.Periodic.wilsonH_continuous (n:=n)
  have b : Continuous (fun U : Config n => slack (Magnetic.wilsonH U)) :=
    continuous_const.sub (continuous_const.smul (a.pow 2))
  have c : Continuous (fun U : Config n => LinkVolume.cutSeries (slack (Magnetic.wilsonH U)) d) :=
    continuous_finset_sum _ (fun k _ => continuous_const.smul (b.pow k))
  exact continuous_const.smul (continuous_const.add (continuous_const.mul
    ((continuous_const.smul a).mul c)))

theorem sign_error (h : Magnetic.gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖LinkVolume.finiteSign (Magnetic.wilsonH U) d - polarity (Magnetic.wilsonH U)‖ ≤
      1024 * (1023/1024:ℝ)^d := by
  let H := Magnetic.wilsonH U
  have w : ‖H‖ ≤ 16 :=
    (Radial.center_norm (LatticeDag.Periodic.frame U)).trans (by norm_num)
  change ‖((1/16:ℂ) • H) * LinkVolume.cutSeries (slack H) d -
    ((1/16:ℂ) • H) * binMatrix (slack H)‖ ≤ _
  rw [norm_sub_rev,← mul_sub]
  apply (norm_mul_le _ _).trans
  rw [norm_smul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left w (norm_nonneg _))
    (LinkVolume.cut_bound (LatticeDag.Periodic.slack_bound h) (by norm_num) d)
    (norm_nonneg _) (by positivity)).trans_eq
  norm_num
  ring

theorem cut_error (h : Magnetic.gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖truncated d U - Magnetic.overlap U‖ ≤ 512 * (1023/1024:ℝ)^d := by
  rw [truncated,Magnetic.overlap,← smul_sub,add_sub_add_left_eq_sub,← mul_sub,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [LinkVolume.chir_size,one_mul]
  exact (mul_le_mul_of_nonneg_left (sign_error h d) (norm_nonneg _)).trans_eq
    (by norm_num; ring)

end ExactContacts.Sampling
