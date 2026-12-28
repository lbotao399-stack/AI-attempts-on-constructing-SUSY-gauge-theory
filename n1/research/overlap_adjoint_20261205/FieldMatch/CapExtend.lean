import CapProfile

/-!
# Upgrade subsequential almost-everywhere convergence using finite angular profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

variable {f : ℝ → Momentum → ℂ}

theorem cap_profile.extend (hf : cap_profile f)
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (h : ∀ᵐ u ∂direction_law, u ∈ upper_cap →
      Tendsto (fun n => f (s n) u) atTop (𝓝 0)) :
    ∀ w ∈ upper_cap, Tendsto (fun n => f (s n) w) atTop (𝓝 0) := by
  obtain ⟨E,_,_,_,v,c,hv,rem⟩ := hf
  let T : Submodule ℂ E :=
    { carrier := {x | Tendsto (fun n => c (s n) x) atTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun n => c (s n) 0) atTop (𝓝 0)
        simp only [map_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun n => c (s n) (x+y)) atTop (𝓝 0)
        change Tendsto (fun n => c (s n) x) atTop (𝓝 0) at hx
        change Tendsto (fun n => c (s n) y) atTop (𝓝 0) at hy
        simpa only [map_add,add_zero] using hx.add hy
      smul_mem' := by
        intro a x hx
        change Tendsto (fun n => c (s n) (a • x)) atTop (𝓝 0)
        change Tendsto (fun n => c (s n) x) atTop (𝓝 0) at hx
        simpa only [map_smul,smul_zero] using hx.const_smul a }
  have eq (u : Momentum) (hu : u ∈ upper_cap) :
      Tendsto (fun n => f (s n) u) atTop (𝓝 0) ↔ v u ∈ T := by
    have a := (rem u hu).comp hs
    change _ ↔ Tendsto (fun n => c (s n) (v u)) atTop (𝓝 0)
    constructor
    · intro g
      simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using g.sub a
    intro g
    simpa only [Function.comp_def,sub_add_cancel,add_zero] using a.add g
  have ea : ∀ᵐ u ∂direction_law, u ∈ upper_cap → v u ∈ T :=
    h.mono fun u hu p => (eq u p).mp (hu p)
  intro w hw
  exact (eq w hw).mpr (upper_closed T.closed_of_finiteDimensional hv ea w hw)

def upper_subsequences (f : ℝ → Momentum → ℂ) :=
  ∀ (l : Filter ℝ) [l.NeBot] [l.IsCountablyGenerated], l ≤ atTop →
    ∃ s : ℕ → ℝ, Tendsto s atTop l ∧ ∀ᵐ u ∂direction_law, u ∈ upper_cap →
      Tendsto (fun n => f (s n) u) atTop (𝓝 0)

theorem cap_profile.everywhere (hf : cap_profile f) (a : upper_subsequences f)
    {w : Momentum} (hw : w ∈ upper_cap) :
    Tendsto (fun t => f t w) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra h
  let s := {t : ℝ | ¬dist (f t w) 0 < ε}
  let l := (atTop : Filter ℝ) ⊓ 𝓟 s
  haveI : l.NeBot := frequently_iff_neBot.mp (by
    change ¬ ∀ᶠ t in atTop, ¬¬dist (f t w) 0 < ε
    simpa only [not_not] using h)
  obtain ⟨u,hu,point⟩ := a l inf_le_left
  have h₁ := hf.extend u (hu.mono_right inf_le_left) point w hw
  have h₂ : ∀ᶠ n in atTop, u n ∈ s :=
    (tendsto_principal.mp (hu.mono_right inf_le_right))
  obtain ⟨n,hn,hn'⟩ := ((Metric.tendsto_nhds.mp h₁ ε he).and h₂).exists
  exact hn' hn

#print axioms XuGap.EnergyUnits.cap_profile.extend
#print axioms XuGap.EnergyUnits.cap_profile.everywhere

end EnergyUnits
end XuGap
