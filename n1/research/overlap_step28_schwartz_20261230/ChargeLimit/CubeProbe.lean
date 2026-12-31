import ChargeLimit.PacketSchwartz
import ChargeLimit.CubeMeasure

/-! A fixed compact joint test that detects a nonzero diagonal mass. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

open Tubes

def window : Test :=
  ((bump 0).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ))
    (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (bump 0).contDiff)

def probe : 𝓢(Points 2,ℂ) := packetTest (fun _ => window)

theorem probe_value (y : Paper.Space) : probe (fun _ => y) = (↑((bump 0 y)^2) : ℂ) := by
  change (∏ _j : Fin 2, (bump 0 y:ℂ)) = _
  simp

theorem probe_compact : HasCompactSupport probe := by
  have h : HasCompactSupport window :=
    (bump 0).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have hc := isCompact_univ_pi (fun _ : Fin 2 => h)
  refine HasCompactSupport.of_support_subset_isCompact hc ?_
  intro x hx j _
  refine subset_tsupport _ ?_
  have he : (∏ i : Fin 2, window (x i)) ≠ 0 := hx
  exact (Finset.prod_ne_zero_iff.mp he) j (Finset.mem_univ _)

lemma positive_square (g : X → ℝ) (hc : Continuous g) (hs : HasCompactSupport g)
    (hz : g 0 ≠ 0) : 0 < ∫ y, g y ^ 2 := by
  have h : HasCompactSupport (fun y => g y ^ 2) :=
    hs.comp_left (g:=fun t : ℝ => t^2) (by norm_num)
  exact (hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    h (fun y => sq_nonneg _) (pow_ne_zero 2 hz)

theorem probe_detects : (∫ y : Paper.Space, probe (fun _ => y)) ≠ 0 := by
  have hz : bump 0 (0:X) ≠ 0 := by
    rw [(bump 0).one_of_mem_closedBall (Metric.mem_closedBall_self
      (bump 0).rIn_pos.le)]
    exact one_ne_zero
  have he : (fun y : Paper.Space => probe (fun _ => y)) =
      fun y => (↑((bump 0 y)^2) : ℂ) := funext probe_value
  rw [he,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr
    (positive_square _ (bump 0).continuous (bump 0).hasCompactSupport hz).ne'

end ChargeLimit.Cubes
