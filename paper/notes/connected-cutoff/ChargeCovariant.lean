import BoostLimit
import TiltedLocal
import WardTarget

/-! # Poincaré covariance from the local current
The regulated fluxes differ by a divergence and spacelike terms on
each compact probe. The remaining vacuum bra term vanishes by adjunction.
No continuity of an unbounded field on the Hilbert space is required. -/
namespace Paper
open Matrix Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

theorem conserved_charge_covariance : ChargeCovariance := by
  intro T hw z y Q Qstar hd hq ha hv a A α ψ χ he
  let Ω : T.domain := ⟨T.vacuum,hw.vacuum_mem⟩
  have hΩ : (Ω:T.H) = T.vacuum := rfl
  have ht (β : Fin 2) (v : T.domain) : ⟪(Ω:T.H),Q β v⟫_ℂ = 0 := by
    rw [← ha,(hv β Ω hΩ).2,inner_zero_left]
  have h0 (v : T.domain) : Tendsto
      (fun R => ⟪(Ω:T.H),(T.frameDifference a A z y α R v:T.H)⟫_ℂ) atTop (𝓝 0) := by
    obtain ⟨u,hu⟩ := hw.frame_preimage a A v
    have h := hw.frame_difference_weak a A z y α Q hq u v hu Ω
    have hI : T.poincare a A Ω = Ω := by rw [hΩ,hw.vacuum_invariant]
    have hz := (T.poincare a A).inner_map_map (Ω:T.H) (Q α u)
    rw [hI,ht] at hz
    simpa only [inner_sub_right,hz,inner_sum,inner_smul_right,ht,mul_zero,
      Finset.sum_const_zero,sub_zero] using h
  apply sub_eq_zero.mp
  refine hw.local_flux_unique hΩ (T.frameDifference a A z y α) h0 ?_ χ _
    (hw.frame_difference_weak a A z y α Q hq ψ χ he)
  intro m g hg
  have hf := eventually_all.mpr fun β : Fin 2 =>
    hw.tilted_local a A z y β (hd (Fin.castAdd 2 β)) m g hg
  filter_upwards [hf] with R hR
  intro v
  simp only [QuantumTheory.frameDifference,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [hR β,smul_comm]

end
end Paper
