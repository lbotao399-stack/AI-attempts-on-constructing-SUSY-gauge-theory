import FiniteTerms

/-!
# Recover norm convergence from matrix elements on finite local expansions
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem finite_test_limit [FiniteDimensional ℂ E] (v : ℝ → E)
    (sep : ∀ x : E, (∀ L : Module.Dual ℂ E,
      Tendsto (fun t => L (v t)) atTop (𝓝 0) → L x = 0) → x = 0) :
    Tendsto v atTop (𝓝 0) := by
  let T : Submodule ℂ (Module.Dual ℂ E) :=
    { carrier := {L | Tendsto (fun t => L (v t)) atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun t => (x+y) (v t)) atTop (𝓝 0)
        change Tendsto (fun t => x (v t)) atTop (𝓝 0) at hx
        change Tendsto (fun t => y (v t)) atTop (𝓝 0) at hy
        simpa only [LinearMap.add_apply,add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun t => (c • x) (v t)) atTop (𝓝 0)
        change Tendsto (fun t => x (v t)) atTop (𝓝 0) at hx
        simpa only [LinearMap.smul_apply,smul_zero] using hx.const_smul c }
  have z : T.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr (sep x ((Submodule.mem_dualCoannihilator x).mp hx))
  have all : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T),z,Submodule.dualAnnihilator_bot]
  let b := Module.finBasis ℂ E
  have hc (i : Fin (Module.finrank ℂ E)) :
      Tendsto (fun t => (b.repr (v t)) i) atTop (𝓝 0) := by
    have h : b.coord i ∈ T := by rw [all]; exact Submodule.mem_top
    exact h
  have h := tendsto_finset_sum Finset.univ (fun i _ => (hc i).smul_const (b i))
  simpa only [zero_smul,Finset.sum_const_zero,b.sum_repr] using h

def vector_limit (u : ℝ → Op H) : Prop :=
  ∀ x y : H, Tendsto (fun t => ⟪x,u t y⟫_ℂ) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem norm_vector_limit {u : ℝ → Op H} (a : Tendsto u atTop (𝓝 0)) :
    vector_limit u := by
  intro x y
  let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  have h := (L.continuous.tendsto 0).comp a
  rw [map_zero] at h
  exact h

theorem vector_norm_limit {u : ℝ → Op H} (a : finite_terms u) (h : vector_limit u) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨U,hU,v,hv,rem⟩ := a
  let w : ℝ → U := fun t => ⟨v t,hv t⟩
  have hw : Tendsto w atTop (𝓝 0) := by
    apply finite_test_limit
    intro z hz
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    let L := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
    have av : Tendsto (fun t => L (v t)) atTop (𝓝 0) := by
      have d : Tendsto (fun t => L (u t)) atTop (𝓝 0) := h x y
      have dr : Tendsto (fun t => L (u t - v t)) atTop (𝓝 0) :=
        norm_vector_limit rem x y
      simpa only [map_sub,sub_sub_cancel,sub_zero] using d.sub dr
    change L z.val = L (0:Op H)
    rw [map_zero]
    exact hz (L.toLinearMap.comp U.subtype) av
  have hv' : Tendsto v atTop (𝓝 0) := continuous_subtype_val.continuousAt.tendsto.comp hw
  simpa only [sub_add_cancel,add_zero] using rem.add hv'

#print axioms XuGap.EnergyUnits.finite_test_limit
#print axioms XuGap.EnergyUnits.norm_vector_limit
#print axioms XuGap.EnergyUnits.vector_norm_limit

end EnergyUnits
end XuGap
