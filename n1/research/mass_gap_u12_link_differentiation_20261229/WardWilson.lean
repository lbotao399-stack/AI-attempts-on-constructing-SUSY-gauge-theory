import XuGap.WardLinkRotation
import XuGap.ActualU1SourceWellDefinedU01

/-!
# Derivative field on the open Wilson neighborhood
-/

noncomputable section
open Filter
open scoped Topology Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (U : Config n)

theorem along_shift (μ : Fin 4) : Along R.flow (fun V => shift V μ) U := by
  apply along_matrix
  intro i j
  unfold shift
  by_cases e : j.1 = advance i.1 μ ∧ i.2.1=j.2.1
  · simp only [if_pos e]
    exact (along_const _).times (along_color R U (i.1,μ) i.2.2 j.2.2).toComplex
  · simp only [if_neg e]
    exact along_const _

theorem along_wilson_lap (μ : Fin 4) : Along R.flow (fun V => wilsonLap V μ) U := by
  have h := along_shift R U μ
  exact (along_const (1 : Op n)).sub ((h.plus h.adjoint).scale (1/2))

theorem along_wilson_diff (μ : Fin 4) : Along R.flow (fun V => wilsonDiff V μ) U := by
  have h := along_shift R U μ
  exact (h.sub h.adjoint).scale (1/2)

theorem along_wilson : Along R.flow wilsonH U := by
  apply (along_const (chir : Op n)).times
  apply (along_const (-1 : Op n)).plus
  apply along_sum Finset.univ
    (fun μ V => wilsonLap V μ + liftSpin (gammaSpin μ) * wilsonDiff V μ)
  intro μ
  exact (along_wilson_lap R U μ).plus
    ((along_const (liftSpin (gammaSpin μ))).times (along_wilson_diff R U μ))

theorem along_dirac (h : ‖slack (wilsonH U)‖ < 1) :
    Along R.flow overlap U :=
  (along_wilson R U).comp (smooth_real_overlap h)

theorem along_majorana (h : ‖slack (wilsonH U)‖ < 1) (m : ℝ) :
    Along R.flow (fun V => majoranaMatrix V m) U :=
  (along_const (charge : Op n)).times
    ((along_const ((m:ℂ) • (1:Op n))).plus ((along_dirac R U h).scale (↑(1-m:ℝ))))

theorem supported_ball (h : ¬ ‖slack (wilsonH U)‖ < 1) (β : ℝ) :
    ∀ᶠ V in 𝓝 U, gaugeDensity β V = 0 := by
  have hc : ContinuousAt (fun V => ‖slack (wilsonH V)‖) U :=
    ((smooth_slack (n := n)).continuous.norm.comp
      XuGap.ActualU1SourceWellDefinedU01.wilsonH_continuous).continuousAt
  have he : (1023:ℝ) / 1024 < ‖slack (wilsonH U)‖ :=
    lt_of_lt_of_le (by norm_num) (le_of_not_gt h)
  filter_upwards [hc.eventually (Ioi_mem_nhds he)] with V hv
  by_contra hn
  exact (not_le.mpr hv) (link_slack hn)

#print axioms XuGap.Measured.along_shift
#print axioms XuGap.Measured.along_wilson_lap
#print axioms XuGap.Measured.along_wilson_diff
#print axioms XuGap.Measured.along_wilson
#print axioms XuGap.Measured.along_dirac
#print axioms XuGap.Measured.along_majorana
#print axioms XuGap.Measured.supported_ball

end XuGap.Measured
