import LocalBounds.BoostWindow
import LocalBounds.ControlledBands

/-!
Quantitative energy-band control for a fixed boost. This gives a
map of the common domain before applying any spinor transformation
or using a covariance identity of unbounded fields.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {K : Set Four} {d : ℝ}


variable {n : Spatial} {e : ℝ}

theorem Compose.boost_dilation (hn : ‖n‖ = 1) (he : 0 < e)
    {p : Four} (hf : ‖p.2‖ ≤ p.1) (hp : p.1 ≤ d) :
    (boost n e p).1 ≤ (e+1/e)*d := by
  have hz : |⟪n,p.2⟫_ℝ| ≤ p.1 := by
    refine le_trans (abs_real_inner_le_norm n p.2) ?_
    rw [hn,one_mul]
    exact hf
  obtain ⟨ha,hb⟩ := abs_le.mp hz
  change (e*(p.1 - ⟪n,p.2⟫_ℝ) + (p.1+⟪n,p.2⟫_ℝ)/e)/2 ≤ _
  calc
    _ ≤ (e*(2*d) + (2*d)/e)/2 := by
      have a : p.1 - ⟪n,p.2⟫_ℝ ≤ 2*d := by linarith
      have b : p.1 + ⟪n,p.2⟫_ℝ ≤ 2*d := by linarith
      gcongr
    _ = _ := by ring

omit [CompleteSpace H] in
theorem Compose.boost_band (B : Boosts S) (hn : ‖n‖ = 1) (he : 0 < e) (d : ℝ) (v : H) :
    S.P ((e+1/e)*d) (B.V n e (S.P d v)) = B.V n e (S.P d v) := by
  classical
  have hm : MeasurableSet (low ((e+1/e)*d)) := measurableSet_le measurable_fst measurable_const
  have hc : Continuous (boost n e) := by unfold boost; fun_prop
  change S.proj (low ((e+1/e)*d)) _ = _
  rw [B.projection hn he _ hm]
  apply congrArg (B.V n e)
  apply S.W.injective
  apply Lp.ext
  filter_upwards [S.proj_apply (hc.measurable hm) (S.P d v),S.P_apply d v,B.cone v]
    with a hx hy hz
  rw [hx,hy]
  by_cases hk : (S.k a).1 ≤ d
  · rcases hz with hf | hf
    · have hu : S.k a ∈ boost n e ⁻¹' low ((e+1/e)*d) := boost_dilation hn he hf hk
      rw [if_pos hu]
    · simp [hf]
  · simp [hk]

theorem Compose.boost_bands (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hn : ‖n‖ = 1) (he : 0 < e) :
    mapsBands s (B.V n e) (e+1/e) := by
  intro d hd v hv
  rw [physical_cut g B action hd.le] at hv
  rw [physical_cut g B action (by positivity)]
  simpa only [hv] using boost_band B hn he d v

theorem Compose.boost_domain (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hn : ‖n‖ = 1) (he : 0 < e) (v : D) :
    B.V n e v ∈ D :=
  band_domain (boost_bands g B action hn he) (by positivity) v

#print axioms XuGap.Compose.boost_dilation
#print axioms XuGap.Compose.boost_band
#print axioms XuGap.Compose.boost_bands
#print axioms XuGap.Compose.boost_domain
end XuGap
