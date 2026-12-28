import EdgeAction

/-! # The spatial remainder from plane covariance without a separate trace or angular rate -/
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
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

variable {f : ℝ → ℝ → Op H}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀}

theorem edge_interval (h : ∀ᶠ e in 𝓝[>] (0:ℝ), finite_terms (f e)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ η, d < η ∧ ∀ e ∈ Ico d η, finite_terms (f e) := by
  obtain ⟨η,hη,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η from hη)] with d hd
  exact ⟨η,hd.2,fun e he => u ⟨hd.1.trans_le he.1,he.2⟩⟩

theorem edge_spatial_error (W : ∀ i, DescendantWord C₀ φ l (components z₀) i)
    (s : Sector J.resolution.smooth)
    (m : finite_modes D W) (hd : 0 < d) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (ht : edge_trace C₀ φ z₀ w f)
    (a : ∃ η, d < η ∧ ∀ e ∈ Ico d η, finite_terms (f e))
    (h : equator_planes C₀ φ z₀ w d) : spatial_error W w d (f d) := by
  obtain ⟨η,hη,fin⟩ := a
  apply norm_spatial_error
  apply diagonal_limit s ((fin d ⟨le_rfl,hη⟩).sub (finite_polar W d w))
  intro x
  obtain ⟨e,he,he',B,hb,act⟩ := h x η hη
  have he₀ := hd.trans_le he
  obtain ⟨v,hv⟩ := capSeries_exists W m e
  have p : small_upper (fun t u => cap_product C₀ φ z₀ e t u - capSeries W D e (v t) u) := by
    apply small_upper_congr (upper_polar_small W he₀.le)
    filter_upwards [hv] with t hv'
    intro u hu
    rw [hv' u hu.1]
    rfl
  have k := cone_probe_limit hw h₀ (cap_product_continuous C₀ φ z₀ he₀.le)
    (edge_jets hw h₀ ht he₀ hb act) (capSeries W D e) (capSeries_regular W D e) v p
    (fin e ⟨he,he'⟩)
  apply k.congr'
  filter_upwards [hv] with t hv'
  rw [hv' _ hw,equator_nested C₀ _ he,ContinuousLinearMap.sub_apply,inner_sub_right]
  change ⟪J.cut d (x:H),f e t (J.cut d (x:H))⟫_ℂ - _ = _
  rw [← edge_eval]
  change ⟪(x:H),(J.cut d * f e t * J.cut d) x⟫_ℂ - _ = _
  rw [edge_trace_nested ht h₀ hd he]

#print axioms XuGap.EnergyUnits.edge_interval
#print axioms XuGap.EnergyUnits.edge_spatial_error

end EnergyUnits
end XuGap
