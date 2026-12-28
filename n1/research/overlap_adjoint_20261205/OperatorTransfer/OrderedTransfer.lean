import CollisionTransfer
import SeparatedGrowth
import LocalBounds.BoostSites

/-!
# Individual ordered products with their original powers

No norm estimate is assumed for a composite, its variations or a
Fourier multiplier. Only the two individual eventual powers enter.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose SpatialInsertion
attribute [local instance] spinTopology

variable {g : Generators m} {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} (q : Charges g P.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {K u ρ L : ℝ} {n : Spatial}
    {v : ℂ} {I : Finset UniformGradient.Chart} {M R : ℝ} {d : ℕ}
    {W : ℕ → Ops D}
open UniformGradient

open Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

include unit mul strong cov in
theorem ordered_even (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T)
    (hv : v ≠ 0) (p : Probe I) (a b : Λ)
    {α β j k : ℝ} (ha : α ∈ Icc (0:ℝ) 3) (hb : β ∈ Icc (0:ℝ) 3)
    (la : (P.point a).block =O[lo] (fun E : ℝ => E^α))
    (lb : (P.point b).block =O[lo] (fun E : ℝ => E^β))
    (wa : spinWeight T (rayAxis p.spinor) j (P.point a))
    (wb : spinWeight T (rayAxis p.spinor) k (P.point b))
    (grade : xor (P.parity a) (P.parity b) = false) (weight : j+k = 2) :
    ∃ A : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ u ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖(r^α*r^β) • operatorTest m (u/r) (inverseAt hv p ρ (u/r))
        (wordValue s (orderedWord g q.positive P a b p.w r) (u/r))‖ ≤ A * u^3 * √ρ := by
  obtain ⟨d,M,h⟩ := ordered_growth g q.positive loc p.spatial p.unit a b ha hb la lb
  obtain ⟨_,_,ordinary⟩ := ordered_bounds g q.positive loc p.spatial p.unit a b
  obtain ⟨A,bound⟩ := even_price q T unit mul strong cov loc var law hv p 2 M d
  refine ⟨A,?_⟩
  intro r hr u hu ρ hρ
  have hr' := zero_lt_one.trans_le hr
  have he := div_pos hu.1 hr'
  have h₀ := ordered_inside g q.positive P p.spatial p.unit hr a b
  rw [grade] at h₀
  have h₁ := ordered_boost g q.positive T unit mul strong cov loc p hr a b wa wb
  rw [weight] at h₁
  have hp (i) := LinePoly.scale (↑(r^α*r^β):ℂ) (h₀ i)
  have hw := scale_boost T h₁ (↑(r^α*r^β):ℂ)
  have a := bound r hr _ (h r hr) hp hw u hu ρ hρ
  rw [value_rescale (ordinary r hr) he,map_smul,Complex.coe_smul] at a
  exact a

include unit mul strong cov in
theorem ordered_odd (loc : P.Local g q.positive t)
    (hv : v ≠ 0) (p : Probe I) (a b : Λ)
    {α β j k : ℝ} (ha : α ∈ Icc (0:ℝ) 3) (hb : β ∈ Icc (0:ℝ) 3)
    (la : (P.point a).block =O[lo] (fun E : ℝ => E^α))
    (lb : (P.point b).block =O[lo] (fun E : ℝ => E^β))
    (wa : spinWeight T (rayAxis p.spinor) j (P.point a))
    (wb : spinWeight T (rayAxis p.spinor) k (P.point b))
    (grade : xor (P.parity a) (P.parity b) = true) (weight : j+k = 3/2) :
    ∃ A : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ u ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖(r^α*r^β) • operatorTest m (u/r) (inverseAt hv p ρ (u/r))
        (wordValue s (orderedWord g q.positive P a b p.w r) (u/r))‖ ≤ A * (u^2 * √u) * (ρ * √ρ) := by
  obtain ⟨d,M,h⟩ := ordered_growth g q.positive loc p.spatial p.unit a b ha hb la lb
  obtain ⟨_,_,ordinary⟩ := ordered_bounds g q.positive loc p.spatial p.unit a b
  obtain ⟨K,hk,small⟩ := probe_radius hv p
  obtain ⟨L,_,cost⟩ := probe_price hv p
  refine ⟨L * localityCost (2*(2+1)) M M d d outerTime * K^((3:ℝ)/2),?_⟩
  intro r hr u hu ρ hρ
  have hr' := zero_lt_one.trans_le hr
  have he := div_pos hu.1 hr'
  have h₀ := ordered_inside g q.positive P p.spatial p.unit hr a b
  rw [grade] at h₀
  have h₁ := ordered_boost g q.positive T unit mul strong cov loc p hr a b wa wb
  rw [weight] at h₁
  have hp (i) := LinePoly.scale (↑(r^α*r^β):ℂ) (h₀ i)
  have hw := scale_boost T h₁ (↑(r^α*r^β):ℂ)
  have a := odd_word g q.positive T unit mul strong cov loc hr' (h r hr) hp 1 (probe_axis p)
    (by norm_num at hw ⊢; exact hw) (inverseAt hv p ρ (u/r)) hu hρ hk
    (fun i a => small _ _ he hρ i (Or.inl a)) (cost _ _).1
  rw [value_rescale (ordinary r hr) he,map_smul,Complex.coe_smul] at a
  exact a

#print axioms XuGap.EnergyUnits.ordered_even
#print axioms XuGap.EnergyUnits.ordered_odd
end EnergyUnits
end XuGap
