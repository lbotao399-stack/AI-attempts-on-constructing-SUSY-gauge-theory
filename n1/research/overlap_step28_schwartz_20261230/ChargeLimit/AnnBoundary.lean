import ChargeLimit.AnnCover
import ChargeLimit.AnnLocal

/-! The boundary error is controlled by a fixed ratio of radii. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma inner_sub (N : ℕ+) : region (N.val / 4 : ℝ) ⊆ shell N := by
  intro x hx
  exact ⟨hx.1,hx.2.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N.val])⟩

lemma boundary (n : 4 ≤ N.val) (i j : Fin 4) :
    |(∫ x in shell N, lead i j x) - ∫ x in boxes N, clipped N i j x| ≤
      48 * (2 * Real.pi^2 * Real.log 8) := by
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  have ht : 1 ≤ (N.val:ℝ)/4 := by linarith
  let s := boxes N ∩ shell N
  let t := region (N.val/4 : ℝ)
  have hs : MeasurableSet s := (boxes_meas _).inter (meas _)
  have hts : t ⊆ s := fun x hx => ⟨covered n hx.2,inner_sub N hx⟩
  have hsi : IntegrableOn radial (shell N) := radial_int _
  have hdiff : ∫ x in shell N \ t, radial x = 2 * Real.pi^2 * Real.log 8 := by
    rw [setIntegral_sdiff (meas _) hsi (inner_sub N),shell,radial_log (double_le N),
      radial_log ht,← mul_sub,← Real.log_div (by positivity) (by positivity)]
    congr 2
    field_simp
    ring
  have hm : MeasurableSet (shell N) := meas _
  have hi : IntegrableOn (lead i j) (shell N) := lead_int _ i j
  rw [clipped,setIntegral_indicator hm,← setIntegral_sdiff hs hi inter_subset_right,
    ← hdiff,← integral_const_mul]
  have hd : shell N \ s ⊆ shell N \ t := fun x h => ⟨h.1,fun ht => h.2 (hts ht)⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hv : IntegrableOn (fun x => 48 * radial x) (shell N) := hsi.const_mul 48
  refine le_trans ?_ (setIntegral_mono_set (hv.mono_set sdiff_subset)
    (Eventually.of_forall (fun x => by unfold radial; positivity))
    (show (shell N \ s) ≤ᵐ[volume] (shell N \ t) from Eventually.of_forall fun _ h => hd h))
  exact setIntegral_mono_on (hi.mono_set sdiff_subset).norm
    (hv.mono_set sdiff_subset) (hm.diff hs) (fun x _ => by rw [Real.norm_eq_abs]; exact bound_lead x i j)

end ChargeLimit.Annulus
