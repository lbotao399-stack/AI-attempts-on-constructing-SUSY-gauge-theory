import Endpoint.Border
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Sharpness at the critical scale in the fixed bare two-draw family. The rate is uniform in the small mass. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {w b y γ : ℝ}

theorem diagonal (r c : ℝ) (hg : 0 < γ) : (ratio r c c)^γ = 0 := by
  simp [ratio,Real.zero_rpow hg.ne']

theorem joint_continuity (r : ℝ) (hg : 0 ≤ γ) :
    Continuous (fun z : ℝ × ℝ => (ratio r z.1 z.2)^γ) := by
  have t : Continuous (fun z : ℝ × ℝ => ratio r z.1 z.2) := by
    unfold ratio
    fun_prop
  exact (Real.continuous_rpow_const hg).comp t

theorem sharp (hw : 0 < w) (hw' : w ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ w)
    (hb : 0 < b) (hb' : b ≤ 1) (hg : 0 ≤ γ) :
    1/(2*3^γ*w^(1-γ)) ≤ signal w y ((spread b b w)^γ) := by
  have h₁ := mul_le_of_le_one_left hw.le hb'
  have h₂ := mul_le_of_le_one_right hb.le (show w ≤ 1 by linarith)
  refine le_trans ?_ (holder hw (by linarith) hy hy' hb (h₁.trans hw') h₂ hg)
  have e : b*w/(3*b) = w/3 := by field_simp; ring
  rw [e,Real.div_rpow hw.le (by norm_num),Real.rpow_sub hw,Real.rpow_one]
  have p := Real.rpow_pos_of_pos hw γ
  have h : 0 < (3:ℝ)^γ := by positivity
  exact le_of_eq (by field_simp; left; ring)

theorem unbounded (hg : 0 ≤ γ) (hu : γ < 1) (M : ℝ) :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∀ b y : ℝ, 0 < b → b ≤ 1 → 0 ≤ y → y ≤ w →
        M < signal w y ((spread b b w)^γ) := by
  have p : 0 < 1-γ := by linarith
  have h : Tendsto (fun w : ℝ => M*(2*3^γ*w^(1-γ))) (𝓝[>] 0) (𝓝 0) := by
    have a := (Real.continuous_rpow_const p.le).continuousAt (x:=(0:ℝ))
    have e := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
      (a.tendsto.const_mul (2*(3:ℝ)^γ) |>.const_mul M)
    simpa only [Real.zero_rpow p.ne',mul_zero] using e
  have h₁ : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/2 := (eventually_lt_nhds (by norm_num :
    (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,self_mem_nhdsWithin,h.eventually (eventually_lt_nhds zero_lt_one)]
    with w hw hp he
  intro b y hb h₀ hy h'
  change 0 < w at hp
  refine lt_of_lt_of_le ?_ (sharp hp hw.le hy h' hb h₀ hg)
  exact (lt_div_iff₀ (by positivity)).mpr he

#print axioms Endpoint.diagonal
#print axioms Endpoint.joint_continuity
#print axioms Endpoint.sharp
#print axioms Endpoint.unbounded

end Endpoint
end
