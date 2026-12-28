import EquatorRows

/-! # A single parameter space for all angular subtraction terms -/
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


open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C₀ : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A₀ : Type} [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] [FiniteDimensional ℂ A₀]
    {D : SphereModes A₀} {z : Z} {w : Momentum} {d e : ℝ}
    (W : ∀ i, DescendantWord C₀ φ l (components z) i)

open Metric

abbrev capParameters (W : ∀ i, DescendantWord C₀ φ l (components z) i)
    (A₀ : Type) [NormedAddCommGroup A₀] [InnerProductSpace ℂ A₀] :=
  ∀ i, Fin (W i).n → ℂ × Module.Dual ℂ A₀

def capSeries (D : SphereModes A₀) (d : ℝ) :
    capParameters W A₀ →ₗ[ℂ] Momentum → Op H where
  toFun a w := ∑ i, components (bar z) i • ∑ k,
    ((a i k).1 + (a i k).2 (D.ev w)) • C₀.full (l ((W i).v k)) d
  map_add' a b := by
    funext w
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
    simp only [add_add_add_comm (a _ _).1 (b _ _).1,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' r a := by
    funext w
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,
      RingHom.id_apply,← smul_add,smul_assoc,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm (components (bar z) i) r _

theorem capSeries_regular (D : SphereModes A₀) (d : ℝ) (a : capParameters W A₀) :
    ContinuousOn (capSeries W D d a) (sphere (0:Momentum) 1) := by
  change ContinuousOn (fun w => ∑ i, components (bar z) i • ∑ k,
    ((a i k).1 + (a i k).2 (D.ev w)) • C₀.full (l ((W i).v k)) d) _
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_const.smul
  apply continuousOn_finset_sum
  intro k _
  exact (continuousOn_const.add ((a i k).2.continuous_of_finiteDimensional.comp_continuousOn
    D.regular)).smul continuousOn_const

omit [FiniteDimensional ℂ A₀] in
theorem capSeries_exists (m : finite_modes D W) (d : ℝ) :
    ∃ a : ℝ → capParameters W A₀, ∀ᶠ t in atTop, ∀ w : Momentum, ‖w‖ = 1 →
      capSeries W D d (a t) w = C₀.full (l (polar_series W t w)) d := by
  classical
  have h : ∀ᶠ t in atTop, ∃ a : capParameters W A₀, ∀ w : Momentum, ‖w‖ = 1 →
      capSeries W D d a w = C₀.full (l (polar_series W t w)) d := by
    filter_upwards [m] with t ht
    choose b v hv using ht
    refine ⟨fun i k => (b i k,v i k),?_⟩
    intro w hw
    simp only [capSeries, LinearMap.coe_mk, AddHom.coe_mk,polar_series,fun i k => hv i k w hw,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨fun t => if ht : T ≤ t then (hT t ht).choose else 0,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [dif_pos ht]
  exact (hT t ht).choose_spec

#print axioms XuGap.EnergyUnits.capSeries_regular
#print axioms XuGap.EnergyUnits.capSeries_exists

end EnergyUnits
end XuGap
