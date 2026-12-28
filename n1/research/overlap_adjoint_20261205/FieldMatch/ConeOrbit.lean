import ConeJets

/-! # Finite spatial rotations retain the same angular control -/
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
    {E : Type} [AddCommGroup E] [Module ℂ E]
    {a : ℝ → Momentum → G}
    {ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum}

def cone_orbit (ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum) :
    (Momentum → G) →ₗ[ℂ] Momentum → Fin n → G where
  toFun f u i := f (ρ i u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cone_preserving (ρ : Momentum ≃ₗᵢ[ℝ] Momentum) :
    MeasurePreserving ρ direction_law direction_law :=
  ⟨ρ.continuous.measurable,direction_invariant _⟩

theorem cone_orbit_regular {f : Momentum → G}
    (p : ContinuousOn f (sphere (0:Momentum) 1)) :
    ContinuousOn (cone_orbit ρ f) (sphere (0:Momentum) 1) := by
  apply continuousOn_pi.mpr
  intro i
  refine p.comp (ρ i).continuous.continuousOn ?_
  intro u hu
  simpa only [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map] using hu

theorem cone_orbit_upper {f : Momentum → G} (h : ∀ i u, ρ i u 0 = u 0)
    (p : ContinuousOn f upper_cap) :
    ContinuousOn (cone_orbit ρ f) upper_cap := by
  apply continuousOn_pi.mpr
  intro i
  exact p.comp (ρ i).continuous.continuousOn (fun u hu =>
    ⟨((ρ i).norm_map _).trans hu.1,by rw [h]; exact hu.2⟩)

theorem cone_orbit_small (h : ∀ i u, ρ i u 0 = u 0) (p : small_upper a) :
    small_upper (fun t => cone_orbit ρ (a t)) := by
  obtain ⟨r,m,k⟩ := p
  let v : Fin n → ℝ → Momentum → ℝ := fun i t u => r t (ρ i u)
  have e (i : Fin n) (t : ℝ) : (∫ u, v i t u ∂direction_law) = ∫ u, r t u ∂direction_law :=
    (cone_preserving (ρ i)).integral_comp (ρ i).toHomeomorph.measurableEmbedding _
  have g : ∀ᶠ t in atTop, ∀ i : Fin n, Integrable (v i t) direction_law := by
    filter_upwards [k] with t ht
    exact fun i => ((cone_preserving (ρ i)).integrable_comp ht.1.aestronglyMeasurable).mpr ht.1
  refine ⟨fun t u => ∑ i, v i t u,?_,?_⟩
  · have d : Tendsto (fun t => ∑ i, ∫ u, v i t u ∂direction_law) atTop (𝓝 0) := by
      simp_rw [e]
      simpa using m.const_mul (n:ℝ)
    apply d.congr'
    filter_upwards [g] with t ht
    exact (integral_finset_sum _ (fun i _ => ht i)).symm
  filter_upwards [k,g] with t ht gt
  refine ⟨integrable_finset_sum _ (fun i _ => gt i),?_⟩
  have q : ∀ᵐ u ∂direction_law, ∀ i, 0 ≤ v i t u ∧
      (ρ i u ∈ upper_cap → ‖a t (ρ i u)‖ ≤ v i t u) :=
    ae_all_iff.mpr (fun i => (cone_preserving (ρ i)).quasiMeasurePreserving.ae ht.2)
  filter_upwards [q] with u hu
  have d : 0 ≤ ∑ i, v i t u := Finset.sum_nonneg (fun i _ => (hu i).1)
  refine ⟨d, fun hs => (pi_norm_le_iff_of_nonneg d).mpr ?_⟩
  intro i
  have r₀ : ρ i u ∈ upper_cap := ⟨((ρ i).norm_map _).trans hs.1,by rw [h]; exact hs.2⟩
  exact ((hu i).2 r₀).trans (Finset.single_le_sum (fun j _ => (hu j).1) (Finset.mem_univ i))

#print axioms XuGap.EnergyUnits.cone_preserving
#print axioms XuGap.EnergyUnits.cone_orbit_regular
#print axioms XuGap.EnergyUnits.cone_orbit_upper
#print axioms XuGap.EnergyUnits.cone_orbit_small

end EnergyUnits
end XuGap
