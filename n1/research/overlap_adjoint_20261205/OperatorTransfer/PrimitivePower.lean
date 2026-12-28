import TransversePatch
import SingleBox

/-!
# Energy power three for the even primitive

The two longitudinal identities estimate the two real slots.
The mixed charge identity estimates the complex slot. Their
sum controls the whole shell, including zero spatial transfer.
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


variable {z y : Z} {a : Λ} {ℓ : Fin 4 → Λ} {B : ℝ → OpH}
  {j : ℝ} {l : ℕ} {R' : ℝ}

include unit mul strong cov in
theorem primitive_power (loc : P.Local g q.positive t)
    (cyclic : (P.build g q.positive t loc).HilbertCyclic)
    (var : rawVariations P q) (law : dottedLaw q T) (p : Probe I)
    (h : testRelations t P q ℓ p.spinor p.w) (odd : P.parity (ℓ 1) = true)
    (even : P.parity (ℓ 3) = false) (wt : siteWeights T P p ℓ)
    (hoff : (P.point (ℓ 2)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2))) :
    (P.point (ℓ 3)).block =O[lo] (fun E : ℝ => E^(3:ℝ)) := by
  have hnull : oddPatch m (companion p) 1 (P.point (ℓ 1)).block :=
    narrow_odd g q.positive T unit mul strong cov p.normalized.1 (companion p) _ 1
      (by norm_num; exact wt.2.1) (cost_nonneg _ _ _ _ _ _) (single_box g q.positive loc odd)
  have pairs := point_pairs q T unit mul strong cov loc var law p even wt.2.2.2
  exact cubic_point g q.positive T unit mul strong cov loc cyclic even wt.2.2.2
    (cubic_split (positive_patch pairs.1)
      (mixed_patch h p.spatial p.normalized.2.1 pairs.1 hnull hoff)
      (negative_patch pairs.2))

#print axioms XuGap.EnergyUnits.primitive_power
end EnergyUnits
end XuGap
