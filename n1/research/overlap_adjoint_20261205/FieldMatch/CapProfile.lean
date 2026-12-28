import CapSupport

/-!
# Continuous finite-dimensional angular coefficients modulo pointwise errors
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

def cap_profile (f : ℝ → Momentum → ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (v : Momentum → E) (c : ℝ → E →ₗ[ℂ] ℂ),
    ContinuousOn v upper_cap ∧ ∀ w ∈ upper_cap,
      Tendsto (fun t => f t w - c t (v w)) atTop (𝓝 0)

variable {f g : ℝ → Momentum → ℂ}

theorem cap_profile.sub (hf : cap_profile f) (hg : cap_profile g) :
    cap_profile (fun t w => f t w - g t w) := by
  obtain ⟨E,_,_,_,v,c,hv,h⟩ := hf
  obtain ⟨F,_,_,_,u,d,hu,k⟩ := hg
  refine ⟨E × F,inferInstance,inferInstance,inferInstance,fun w => (v w,u w),
    fun t => (c t).coprod (-d t),hv.prodMk hu,?_⟩
  intro w hw
  have a := (h w hw).sub (k w hw)
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards with t
  simp only [LinearMap.coprod_apply,LinearMap.neg_apply]
  abel

theorem cap_profile.add (hf : cap_profile f) (hg : cap_profile g) :
    cap_profile (fun t w => f t w + g t w) := by
  obtain ⟨E,_,_,_,v,c,hv,h⟩ := hf
  obtain ⟨F,_,_,_,u,d,hu,k⟩ := hg
  refine ⟨E × F,inferInstance,inferInstance,inferInstance,fun w => (v w,u w),
    fun t => (c t).coprod (d t),hv.prodMk hu,?_⟩
  intro w hw
  have a := (h w hw).add (k w hw)
  rw [add_zero] at a
  exact a.congr' (Eventually.of_forall fun t =>
    sub_add_sub_comm (f t w) (c t (v w)) (g t w) (d t (u w)))

theorem cap_profile.product {v : Momentum → ℂ} (h : ContinuousOn v upper_cap) (c : ℝ → ℂ) :
    cap_profile (fun t w => c t * v w) := by
  refine ⟨ℂ,inferInstance,inferInstance,inferInstance,v,fun t => c t • LinearMap.id,h,?_⟩
  intro w _
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,sub_self]
  exact tendsto_const_nhds

theorem cap_profile.constant (c : ℝ → ℂ) : cap_profile (fun t _ => c t) := by
  simpa only [mul_one] using cap_profile.product (continuousOn_const (c := (1:ℂ))) c

theorem cap_profile.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → Momentum → ℂ}
    (a : ∀ i, cap_profile (u i)) : cap_profile (fun t w => ∑ i ∈ s, u i t w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cap_profile.constant (fun _ => 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (a i).add ih

theorem cap_profile.error (hf : cap_profile f)
    (a : ∀ w ∈ upper_cap, Tendsto (fun t => g t w - f t w) atTop (𝓝 0)) :
    cap_profile g := by
  obtain ⟨E,_,_,_,v,c,hv,h⟩ := hf
  refine ⟨E,inferInstance,inferInstance,inferInstance,v,c,hv,?_⟩
  intro w hw
  simpa only [sub_add_sub_cancel,add_zero] using (a w hw).add (h w hw)

theorem cap_profile.congr (hf : cap_profile f)
    (a : ∀ w ∈ upper_cap, ∀ᶠ t in atTop, f t w = g t w) : cap_profile g :=
  hf.error fun w hw => tendsto_const_nhds.congr' ((a w hw).mono fun _ e => (sub_eq_zero.mpr e.symm).symm)

#print axioms XuGap.EnergyUnits.cap_profile.sub
#print axioms XuGap.EnergyUnits.cap_profile.add
#print axioms XuGap.EnergyUnits.cap_profile.product
#print axioms XuGap.EnergyUnits.cap_profile.constant
#print axioms XuGap.EnergyUnits.cap_profile.sum
#print axioms XuGap.EnergyUnits.cap_profile.error
#print axioms XuGap.EnergyUnits.cap_profile.congr

end EnergyUnits
end XuGap
