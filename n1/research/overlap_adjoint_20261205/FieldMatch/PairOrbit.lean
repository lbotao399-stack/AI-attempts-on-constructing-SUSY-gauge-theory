import PairSphere

/-!
# Identification of the angular average with the neutral orbit

A measurable transitive rotation action suffices. Only left invariance
of the given probability is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem neutral_inverse : μ = μ.inv := by
  letI : IsProbabilityMeasure μ.inv :=
    isProbabilityMeasure_map (measurable_inv (G := G)).aemeasurable
  ext s hs
  let a : G → ℝ≥0∞ := s.indicator 1
  have hm : Measurable a := measurable_one.indicator hs
  have b (g : G) : ∫⁻ k, a (g*k) ∂μ = μ s := by
    rw [← lintegral_map hm (measurable_const_mul g),map_mul_left_eq_self]
    exact lintegral_indicator_one hs
  have c (k : G) : ∫⁻ g, a (g*k) ∂μ.inv = μ.inv s := by
    rw [← lintegral_map hm (measurable_mul_const k),map_mul_right_eq_self]
    exact lintegral_indicator_one hs
  have m : Measurable (Function.uncurry fun g k : G => a (g*k)) :=
    hm.comp (measurable_fst.mul measurable_snd)
  have e := lintegral_lintegral_swap (μ := μ.inv) (ν := μ) m.aemeasurable
  simpa only [b,c,lintegral_const,measure_univ,mul_one] using e

structure PairOrbit (G : Type) [Group G] [MeasurableSpace G] where
  base : Momentum
  unit : ‖base‖ = 1
  rot : G → Momentum ≃ₗᵢ[ℝ] Momentum
  law : ∀ g k x, rot (g*k) x = rot g (rot k x)
  moves : ∀ w : Momentum, ‖w‖ = 1 → ∃ g, rot g base = w
  joint : Measurable (fun p : G × Momentum => rot p.1 p.2)

variable (P : PairOrbit G)

def PairOrbit.direction (g : G) := P.rot g P.base

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem PairOrbit.measurable : Measurable P.direction :=
  P.joint.comp (measurable_id.prodMk measurable_const)

theorem orbit_probability : μ.map P.direction = direction_law := by
  letI := direction_prob
  letI : μ.IsMulRightInvariant := (neutral_inverse μ).symm ▸
    (inferInstance : μ.inv.IsMulRightInvariant)
  ext s hs
  let a : Momentum → ℝ≥0∞ := s.indicator 1
  have hm : Measurable a := measurable_one.indicator hs
  have b (g : G) : ∫⁻ w, a (P.rot g w) ∂direction_law = direction_law s := by
    rw [← lintegral_map hm (P.rot g).continuous.measurable,direction_invariant]
    exact lintegral_indicator_one hs
  have c : (fun w => ∫⁻ g, a (P.rot g w) ∂μ) =ᵐ[direction_law]
      (fun _ => μ.map P.direction s) := by
    filter_upwards [direction_support] with w hw
    obtain ⟨k,rfl⟩ := P.moves w hw.1
    calc
      _ = ∫⁻ g, (a ∘ P.direction) (g*k) ∂μ := by simp only [Function.comp_apply,
        PairOrbit.direction,P.law]
      _ = ∫⁻ g, (a ∘ P.direction) g ∂μ := by
        rw [← lintegral_map (hm.comp P.measurable) (measurable_mul_const k),map_mul_right_eq_self]
      _ = μ.map P.direction s := by
        rw [← lintegral_indicator_one hs,lintegral_map hm P.measurable]
        rfl
  have m : Measurable (Function.uncurry fun g w => a (P.rot g w)) := hm.comp P.joint
  have e := lintegral_lintegral_swap (μ := μ) (ν := direction_law) m.aemeasurable
  rw [lintegral_congr_ae c] at e
  simpa only [b,lintegral_const,measure_univ,mul_one] using e.symm

#print axioms XuGap.EnergyUnits.neutral_inverse
#print axioms XuGap.EnergyUnits.PairOrbit.measurable
#print axioms XuGap.EnergyUnits.orbit_probability
end EnergyUnits
end XuGap
