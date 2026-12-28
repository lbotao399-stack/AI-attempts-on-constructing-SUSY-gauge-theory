import ConeReading

/-! # Recovering a fixed ray from angular Wilson data and a raw transport equation -/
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

/-- A condition on the raw, fixed-separation product. The bounds on the
two operator tests need only be finite on each curve separately. -/
def cone_transport (a : ℝ → Momentum → G) (q : ℝ → ℂ)
    (w : Momentum) (R₀ : Module.Dual ℂ G) : Prop :=
  ∀ u ∈ ball (0:Momentum) 1, 0 < u 0 →
    ∃ L D : ℝ → G →L[ℂ] ℂ, ContinuousOn L (Icc 0 1) ∧ ContinuousOn D (Icc 0 1) ∧
      (L 0).toLinearMap = R₀ ∧
      ∀ᶠ t in atTop,
        Integrable (fun s : ℝ => (s:ℂ)^4 * D s (a t (cone_direction w s u))) cone_interval →
        ∃ f : ℝ → ℂ, f 0 = q t ∧ ContinuousOn f (Icc 0 1) ∧
        (∀ s ∈ Ioc (0:ℝ) 1, f s = L s (a t (cone_direction w s u))) ∧
        ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f ((s:ℂ)^4 * D s (a t (cone_direction w s u))) s

theorem cone_along (S₀ : E →ₗ[ℂ] Momentum → G)
    (p : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (b : ∀ t, ContinuousOn (a t) upper_cap) (d : cone_transport a q w R₀)
    (hu : u ∈ ball (0:Momentum) 1) (h : 0 < u 0) {l : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (r : ℕ → ℝ → ℝ) (c : Tendsto (fun n => ∫ s, ‖r n s‖ ∂cone_interval) atTop (𝓝 0))
    (m : ∀ᶠ n in atTop, Integrable (r n) cone_interval ∧
      ∀ᵐ s ∂cone_interval, s^4 * ‖a (l n) (cone_direction w s u) -
        S₀ (v (l n)) (cone_direction w s u)‖ ≤ ‖r n s‖) :
    Tendsto (fun n => q (l n) - R₀ (S₀ (v (l n)) w)) atTop (𝓝 0) := by
  obtain ⟨L,D,hL,hD,e,g⟩ := d u hu h
  obtain ⟨K,hK,y⟩ := cone_price hL hD
  obtain ⟨reg,sph⟩ := cone_continuous hw h₀ h
  let S : E →ₗ[ℂ] ℝ → G := {
    toFun x s := S₀ x (cone_direction w s u)
    map_add' := by intro x y; simp only [map_add,Pi.add_apply]; rfl
    map_smul' := by intro z x; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]; rfl }
  have ps (x : E) : ContinuousOn (S x) (Icc 0 1) := (p x).comp reg sph
  have aa (t : ℝ) : ContinuousOn (fun s => a t (cone_direction w s u)) (Ioc 0 1) :=
    (b t).comp (reg.mono Ioc_subset_Icc_self) (fun _ hs => cone_upper h₀ h hs)
  have z (x : E) : R₀ (S₀ x w) = L 0 (S x 0) := by
    change _ = L 0 (S₀ x (cone_direction w 0 u))
    rw [cone_start hw,← e]
    rfl
  simp_rw [z]
  apply cone_reading_limit S ps hL hD (fun n => v (l n)) (fun n => q (l n))
  intro j hj
  have t := c.const_mul ((j^5)⁻¹ * K)
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hl.eventually g,m] with n hn hm
  obtain ⟨f,e₀,hf,he,df⟩ := hn (cone_derivative_integrable (aa _) (ps _) hD hm.1 hm.2)
  rw [← e₀]
  exact cone_estimate (aa _) (ps _) hL hD hf he df hm.1 hm.2 hj hK y

theorem cone_endpoint (S₀ : E →ₗ[ℂ] Momentum → G)
    (p : ∀ x, ContinuousOn (S₀ x) (sphere (0:Momentum) 1)) (v : ℝ → E)
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (b : ∀ t, ContinuousOn (a t) upper_cap) (d : cone_transport a q w R₀)
    (m : small_upper (fun t x => a t x - S₀ (v t) x)) :
    Tendsto (fun t => q t - R₀ (S₀ (v t) w)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra j
  let U := {t : ℝ | ¬dist (q t - R₀ (S₀ (v t) w)) 0 < ε}
  let l := (atTop : Filter ℝ) ⊓ 𝓟 U
  haveI : l.NeBot := frequently_iff_neBot.mp (by
    change ¬ ∀ᶠ t in atTop, ¬¬dist (q t - R₀ (S₀ (v t) w)) 0 < ε
    simpa only [not_not] using j)
  obtain ⟨x,hx⟩ := exists_seq_tendsto l
  have e : Tendsto x atTop atTop := hx.mono_right inf_le_left
  obtain ⟨u,k,r,hu,h,hk,c,f⟩ := cone_sequence m hw h₀ e
  have a₁ := cone_along S₀ p v hw h₀ b d hu h (e.comp hk.tendsto_atTop) r c f
  have a₂ : ∀ᶠ n in atTop, x (k n) ∈ U :=
    tendsto_principal.mp ((hx.comp hk.tendsto_atTop).mono_right inf_le_right)
  obtain ⟨n,hn,h₃⟩ := ((Metric.tendsto_nhds.mp a₁ ε he).and a₂).exists
  exact h₃ hn

#print axioms XuGap.EnergyUnits.cone_along
#print axioms XuGap.EnergyUnits.cone_endpoint

end EnergyUnits
end XuGap
