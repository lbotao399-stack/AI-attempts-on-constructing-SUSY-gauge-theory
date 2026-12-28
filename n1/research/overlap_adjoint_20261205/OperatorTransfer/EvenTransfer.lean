import RayCommutator
import ScaledBrackets
import LocalBounds.RayAxis

/-!
# The full even operator estimate

Both odd estimates use the same reciprocal transfer test. The two
inner powers of u are 7/2. The two outer charges cost 2√u each.
Cancel uρ only after combining the two chiral orders.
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

include unit mul strong cov in
theorem even_word (loc : P.Local g q.positive t) (var : rawVariations P q)
    (hv : v ≠ 0) (p : Probe I) (hn : ‖n‖ = 1) (law : rayWeightLaw q T n p.spinor)
    (hr : 1 ≤ r) (h : wholeBounds (sector s (zero_lt_one.trans_le hr)) W M d)
    (poly : ∀ i, LinePoly P g q.positive (diamond 0 (r*R)) false (W i))
    (wt : wordBoost T n 2 W)
    (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ) (hk : 0 < K)
    (small : ∀ k, (innerTest hv p ρ (u/r)).f k ≠ 0 → ‖k‖ ≤ K*(u/r*ρ))
    (cost : kernelNorm (innerTest hv p ρ (u/r)) ≤ L) :
    ‖operatorTest m (u/r) (inverseAt hv p ρ (u/r)) (wordValue s W (u/r))‖ ≤
      4 * (L * localityCost (2*(R+1)) (4*M) (4*M) (d+1) (d+1) outerTime *
        K^((3:ℝ)/2)) * u^3 * √ρ := by
  have hr' := zero_lt_one.trans_le hr
  have he := div_pos hu.1 hr'
  let Q := rayOp q p.spinor
  let C := L * localityCost (2*(R+1)) (4*M) (4*M) (d+1) (d+1) outerTime * K^((3:ℝ)/2)
  have h₀ := original_bounds hr h
  have both := scaled_brackets q (companion p) hr' h
  have hp := chiral_sequence g q.positive var p.spinor poly
  have inner (B : Ops D)
      (hB : wholeBounds (sector s hr') (fun i => (↑(√r):ℂ) • wordBracket B W i) (4*M) (d+1))
      (h₁ : wholeBounds s (wordBracket B W) (4*(M*r^d)) (d+1))
      (h₂ : ∀ i, LinePoly P g q.positive (diamond 0 (r*R)) true (wordBracket B W i))
      (h₃ : wordBoost T n (2+1/2) (wordBracket B W)) :
      ‖√r • operatorTest m (u/r) (innerTest hv p ρ (u/r)) (wordValue s (wordBracket B W) (u/r))‖ ≤
        C * (u^3 * √u) * (ρ * √ρ) := by
    have h₄ := odd_word g q.positive T unit mul strong cov loc hr' hB
      (fun i => LinePoly.scale _ (h₂ i)) 2 hn (scale_boost T (by norm_num at h₃ ⊢; exact h₃) _)
      _ hu hρ hk small cost
    rw [value_rescale h₁ he,map_smul,Complex.coe_smul] at h₄
    exact h₄
  have hq := ray_bounds q (companion p) h₀
  have ha := inner Q both.1 hq.1 hp.1 (bracket_weight T Q law.1 law.2 wt)
  have b := bracket_weight T Q.dagger law.2 (by rw [Ops.involution]; exact law.1) wt
  have hb := inner Q.dagger both.2 hq.2 hp.2 b
  have deriv := scale_orders hr' (mul_div_cancel₀ u hr'.ne')
    (unscaled_orders q hv p he hρ h₀)
  have a := SpatialInsertion.even hu.1 hρ deriv ha hb
  exact a.trans_eq (by change 2*(C+C) * u^3 * √ρ = 4*C * u^3 * √ρ; ring)

#print axioms XuGap.EnergyUnits.even_word
end EnergyUnits
end XuGap
