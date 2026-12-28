import D4Bridge.FixedIntegral

/-! At each fixed radial shell the far endpoint gains a full
energy power. It can absorb one power of the relative transfer. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

theorem fixed_shell (h : ShellEstimate P o 1 a b X) : X ∈ fixedRadius H a b := by
  obtain ⟨C,hc,k⟩ := h.bound
  exact ⟨C,hc,fun s hs hu => small_energy.mono fun E he => k E he.1 he.2 s hs hu⟩

theorem fixed_far {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖X E s‖ ≤ K * E^((9:ℝ)/2) * s^((3:ℝ)/2)) :
    X ∈ fixedRadius H (7/2) (5/2) := by
  refine ⟨K,hk,fun s hs hu => ?_⟩
  filter_upwards [small_energy,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with E he hl
  have he' := he.1
  have l : E ≤ s := le_of_lt hl
  apply (h E he.1 he.2 s hs hu).trans
  rw [show (9:ℝ)/2 = 7/2+1 by norm_num, show (5:ℝ)/2 = 3/2+1 by norm_num,
    Real.rpow_add_one he'.ne', Real.rpow_add_one hs.ne']
  calc
    _ = K * E^((7:ℝ)/2) * s^((3:ℝ)/2) * E := by ring
    _ ≤ K * E^((7:ℝ)/2) * s^((3:ℝ)/2) * s := by gcongr
    _ = _ := by ring

theorem fixed_charge {Q : ℝ → H →L[ℂ] H}
    (hq : ∀ E : ℝ, 0 < E → E ≤ 1 → ‖Q E‖ ≤ 2*Real.sqrt E)
    (h : X ∈ fixedRadius H 3 (5/2)) :
    (fun E s => bandAct (Q E) false (X E s)) ∈ fixedRadius H (7/2) (5/2) := by
  obtain ⟨K,hk,k⟩ := h
  refine ⟨4*K,by positivity,fun s hs hu => ?_⟩
  filter_upwards [small_energy,k s hs hu] with E he hb
  apply (bandAct_bound (hq E he.1 he.2) false hb).trans_eq
  rw [Real.sqrt_eq_rpow,show (7:ℝ)/2 = 3 + 1/2 by norm_num,Real.rpow_add he.1]
  ring

#print axioms XuGap.NativeSchwartz.fixed_shell
#print axioms XuGap.NativeSchwartz.fixed_far
#print axioms XuGap.NativeSchwartz.fixed_charge
end XuGap.NativeSchwartz
