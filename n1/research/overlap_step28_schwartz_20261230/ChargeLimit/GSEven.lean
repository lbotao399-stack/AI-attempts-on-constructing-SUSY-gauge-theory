import ChargeLimit.GSFlip

/-! The real energy is exactly even by the Weyl permutation, so its first derivative vanishes along each real path. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}

lemma G_flip (f : Sites N) (i : Fin 4) (c : Root) (h t : ℝ) :
    G f i c h (-t) = G f i (flip c) h t := by simp only [G,R_flip]

lemma Q_flip (f : Sites N) (i : Fin 4) (c : Root) (h t : ℝ) :
    Q f i c h (-t) = Q f i (flip c) h t := by simp only [Q,G_flip,R_flip,W_flip]

theorem even (f : Sites N) (i : Fin 4) (h t : ℝ) :
    energy f i h (-t) = energy f i h t := by
  unfold energy
  conv_rhs => rw [← Equiv.sum_comp flip]
  have he (c : Root) := Q_flip f i c h 0
  have hg (c : Root) := G_flip f i c h 0
  simp only [neg_zero] at he hg
  simp only [Q_flip,G_flip,← he,← hg]

lemma stationary {P : ℝ → ℝ} (hp : ContDiffAt ℝ 2 P 0) (he : ∀ t, P (-t) = P t) :
    HasDerivAt P 0 0 := by
  have hh := deriv_comp_neg P 0
  rw [neg_zero,show (fun t => P (-t)) = P from funext he] at hh
  have hv : deriv P 0 = 0 := by linarith
  exact (hp.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hv

lemma zero (f : Sites N) (i : Fin 4) (h : ℝ) : energy f i h 0 = 0 := by
  unfold energy
  refine Finset.sum_eq_zero fun c _ => ?_
  have he (z : ℂ) : Real.log ‖z/z‖ = 0 := by
    by_cases hz : z = 0
    · simp [hz]
    simp [div_self hz]
  rw [he,he,zero_div,sub_zero]

end ChargeLimit.VectorLoop.Secant
