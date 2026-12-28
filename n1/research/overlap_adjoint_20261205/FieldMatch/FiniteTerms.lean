import SpatialGap

/-!
# Finite local coefficients up to norm-vanishing errors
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

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : ℝ → E}

def finite_terms (f : ℝ → E) : Prop :=
  ∃ U : Submodule ℂ E, FiniteDimensional ℂ U ∧
    ∃ v : ℝ → E, (∀ t, v t ∈ U) ∧ Tendsto (fun t => f t - v t) atTop (𝓝 0)

theorem finite_terms.multiple (x : E) (c : ℝ → ℂ) :
    finite_terms (fun t => c t • x) := by
  refine ⟨Submodule.span ℂ {x},Module.Finite.span_singleton ℂ x,fun t => c t • x,?_,?_⟩
  · exact fun t => Submodule.smul_mem _ (c t) (Submodule.subset_span (Set.mem_singleton x))
  simpa only [sub_self] using (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (0:E)) atTop (𝓝 0))

theorem finite_terms.constant (x : E) : finite_terms (fun _ => x) := by
  simpa only [one_smul] using finite_terms.multiple x (fun _ => 1)

theorem finite_terms.limit {x : E} (h : Tendsto f atTop (𝓝 x)) : finite_terms f := by
  refine ⟨Submodule.span ℂ {x},Module.Finite.span_singleton ℂ x,fun _ => x,
    fun _ => Submodule.subset_span (Set.mem_singleton x),?_⟩
  simpa only [sub_self] using h.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => x) atTop (𝓝 x))

theorem finite_terms.add (a : finite_terms f) (b : finite_terms g) :
    finite_terms (fun t => f t + g t) := by
  obtain ⟨U,hU,v,hv,ha⟩ := a
  obtain ⟨W,hW,w,hw,hb⟩ := b
  refine ⟨U ⊔ W,Submodule.finiteDimensional_sup U W,fun t => v t + w t,?_,?_⟩
  · exact fun t => Submodule.mem_sup.mpr ⟨_,hv t,_,hw t,rfl⟩
  have h := ha.add hb
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun t => sub_add_sub_comm (f t) (v t) (g t) (w t))

theorem finite_terms.map (a : finite_terms f) (L : E →L[ℂ] G) :
    finite_terms (fun t => L (f t)) := by
  obtain ⟨U,hU,v,hv,ha⟩ := a
  refine ⟨U.map L.toLinearMap,inferInstance,fun t => L (v t),
    fun t => Submodule.mem_map_of_mem (hv t),?_⟩
  simpa only [Function.comp_def,map_sub,map_zero] using (L.continuous.tendsto 0).comp ha

theorem finite_terms.sub (a : finite_terms f) (b : finite_terms g) :
    finite_terms (fun t => f t - g t) := by
  simpa only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,sub_eq_add_neg] using
    a.add (b.map (-(ContinuousLinearMap.id ℂ E)))

theorem finite_terms.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → E}
    (a : ∀ i, finite_terms (u i)) : finite_terms (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finite_terms.constant (0 : E)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (a i).add ih

theorem finite_terms.agree (a : finite_terms f) (h : f =ᶠ[atTop] g) : finite_terms g := by
  obtain ⟨U,hU,v,hv,ha⟩ := a
  exact ⟨U,hU,v,hv,ha.congr' (h.mono (fun t he => congrArg (· - v t) he))⟩

#print axioms XuGap.EnergyUnits.finite_terms.multiple
#print axioms XuGap.EnergyUnits.finite_terms.constant
#print axioms XuGap.EnergyUnits.finite_terms.limit
#print axioms XuGap.EnergyUnits.finite_terms.add
#print axioms XuGap.EnergyUnits.finite_terms.map
#print axioms XuGap.EnergyUnits.finite_terms.sub
#print axioms XuGap.EnergyUnits.finite_terms.sum
#print axioms XuGap.EnergyUnits.finite_terms.agree

end EnergyUnits
end XuGap
