import ConeExtension

/-! # Spatial endpoint from five raw derivatives on the open cap -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {a : ℝ → Momentum → G} {q : ℝ → ℂ} {w u : Momentum}
    {R₀ : Module.Dual ℂ G}

/-- A raw jet requirement on interior points only. No bound on the
derivatives or rate of approach to the equator is part of this input. -/
def cone_jets (a : ℝ → Momentum → G) (q : ℝ → ℂ)
    (w : Momentum) (R₀ : Module.Dual ℂ G) : Prop :=
  ∀ u ∈ ball (0:Momentum) 1, 0 < u 0 →
    ∃ J : ℕ → ℝ → G →L[ℂ] ℂ, (∀ i : ℕ, i ≤ 5 → ContinuousOn (J i) (Icc 0 1)) ∧
      (J 0 0).toLinearMap = R₀ ∧ ∀ᶠ t in atTop,
        Tendsto (fun s => J 0 s (a t (cone_direction w s u))) (𝓝[>] (0:ℝ)) (𝓝 (q t)) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, ∀ i : ℕ, i < 5 →
          HasDerivAt (fun v => J i v (a t (cone_direction w v u)))
            (J (i+1) s (a t (cone_direction w s u))) s

theorem cone_jets_transport (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (b : ∀ t, ContinuousOn (a t) upper_cap) (d : cone_jets a q w R₀) :
    cone_transport a q w R₀ := by
  intro u hu h
  obtain ⟨J,p,k,jet⟩ := d u hu h
  let D := fun s => ((24:ℂ)⁻¹) • J 5 s
  refine ⟨cone_probe J,D,cone_probe_continuous p,
    continuousOn_const.smul (p 5 le_rfl),by rw [cone_probe_zero,k],?_⟩
  filter_upwards [jet] with t ht
  intro j
  let v := fun s => a t (cone_direction w s u)
  let F := fun i s => J i s (v s)
  have c : ContinuousOn v (Ioc 0 1) := (b t).comp
    ((cone_continuous hw h₀ h).1.mono Ioc_subset_Icc_self) (fun _ hs => cone_upper h₀ h hs)
  have l (i : ℕ) (hi : i ≤ 5) : ContinuousOn (F i) (Ioc 0 1) :=
    ((p i hi).mono Ioc_subset_Icc_self).clm_apply c
  have e (s : ℝ) : (s:ℂ)^4 * D s (v s) = cone_kernel F 0 s := by
    rw [cone_kernel_zero]
    simp only [D,F,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have r : Integrable (cone_kernel F 0) cone_interval := by
    rw [← funext e]
    exact j
  obtain ⟨f,z,hf,m,g⟩ := cone_taylor_extension l ht.2 r ht.1
  refine ⟨f,z,hf,fun s hs => (m s hs).trans (cone_probe_value J v s).symm,?_⟩
  intro s hs
  change HasDerivAt f ((s:ℂ)^4 * D s (v s)) s
  rw [e]
  exact g s hs

theorem cone_raw_endpoint (S₀ : E →ₗ[ℂ] Momentum → G)
    (p : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (b : ∀ t, ContinuousOn (a t) upper_cap) (d : cone_jets a q w R₀)
    (m : small_upper (fun t x => a t x - S₀ (v t) x)) :
    Tendsto (fun t => q t - R₀ (S₀ (v t) w)) atTop (𝓝 0) :=
  cone_endpoint S₀ p v hw h₀ b (cone_jets_transport hw h₀ b d) m

#print axioms XuGap.EnergyUnits.cone_jets_transport
#print axioms XuGap.EnergyUnits.cone_raw_endpoint

end EnergyUnits
end XuGap
