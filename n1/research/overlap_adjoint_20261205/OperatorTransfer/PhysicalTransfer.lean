import SixProducts
import LocalBounds.PhysicalSites
import LocalBounds.TensorExpansion

/-!
# Discharge of transferBounds

Only the site fields are given individual powers. The two collision
families come from the same tensor expansion and the same cut map.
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

open Asymptotics Displace.Terms
local notation "lo" => 𝓝[>] (0:ℝ)

include unit mul strong cov in
theorem transfer (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe I) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents P ℓ v x)
    (p₀ : P.parity (ℓ 0) = false) (p₁ : P.parity (ℓ 1) = true)
    (p₂ : P.parity (ℓ 2) = true) (p₃ : P.parity (ℓ 3) = false)
    (wt : siteWeights T P p ℓ) (low : sitePowers P ℓ)
    {X Y : ℝ → OpH} (h : wholeBounds s W M d)
    (poly : ∀ i, LinePoly P g q.positive (diamond 0 R) false (W i))
    (wp : wordBoost T (rayAxis p.spinor) 2 W)
    (hx₀ : X =ᶠ[lo] wordValue s W) (hy : highComponents T P Y) :
    transferBounds hv p x X Y := by
  obtain ⟨A,ha⟩ := six q T unit mul strong cov loc var law hv p ℓ hx p₀ p₁ p₂ p₃ wt low
  obtain ⟨B,hb⟩ := collision_even q T unit mul strong cov loc var law hv p h poly wp hx₀
  obtain ⟨C,hc⟩ := collision_high q T unit mul strong cov loc hv p hy
  let D₀ := max A (max B C)
  refine ⟨D₀,ha _ (le_max_left _ _),?_⟩
  filter_upwards [hb,hc,self_mem_nhdsWithin] with e h₁ h₂ he
  intro ρ hρ
  have he' : 0 < e := he
  have hr := hρ.1
  have b : B ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have c : C ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(h₁ ρ hρ).trans (by gcongr),(h₂ ρ hρ).trans (by gcongr)⟩

variable {Ω A B J₀ Y E T₀ W₀ J O : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W₀] [Module ℂ W₀] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P₀ : Separated J₀ Y} {S₀ : DottedSpin Y Z}
    {K₀ : Momentum → UnitGradient D₀ S₀ P₀ E} {fp : FinitePart}

include unit mul strong cov in
theorem tensor_transfer (loc : P.Local g q.positive hookTests) (var : rawVariations P q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe I) (ℓ : Fin 4 → Λ)
    {x : ℕ → ℝ → physicalSite q p.spinor p.w} (hx : siteComponents P ℓ v x)
    (p₀ : P.parity (ℓ 0) = false) (p₁ : P.parity (ℓ 1) = true)
    (p₂ : P.parity (ℓ 2) = true) (p₃ : P.parity (ℓ 3) = false)
    (wt : siteWeights T P p ℓ) (low : sitePowers P ℓ)
    {cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H} {X Y₁ : E} {ξ : ℂ}
    (h : tensorExpansion T T₀ W₀ J O K₀ fp cut ξ p.spinor p.w x X Y₁) :
    expansionAt T₀ W₀ J O K₀ fp cut ξ p.spinor p.w x X Y₁ ∧
    transferBounds hv p x (fun e => cut p.w e X) (fun e => cut p.w e Y₁) := by
  obtain ⟨he,hy⟩ := tensor_expansion T p.normalized.1 h
  obtain ⟨old,W,R,M,d,hw,hp,wb,x₀⟩ :=
    weighted_expansion (q := q) T unit mul strong cov loc p hx p₃ (p₃.trans p₀.symm)
      (p₂.trans p₁.symm) wt he
  exact ⟨old,transfer q T unit mul strong cov loc var law hv p ℓ hx p₀ p₁ p₂ p₃ wt low
    hw hp wb x₀ hy⟩

#print axioms XuGap.EnergyUnits.transfer
#print axioms XuGap.EnergyUnits.tensor_transfer
end EnergyUnits
end XuGap
