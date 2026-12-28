import BoostedTest
import SpacelikeBox

/-!
# Arbitrary odd point fields

The time bump and the separation constant are independent of the
axis and field. The two prices use the field and its actual dual.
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

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {F K u ρ L : ℝ} {n : Spatial}

variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ}

theorem outer_short : 4*1*outerTime.rOut ≤ 1 := by
  change 4*1*((1:ℝ)/8) ≤ 1
  norm_num

def singleCost (P : PointFamily m Λ) (a : Λ) :=
  localityCost 1 (P.point a).cost (P.point (P.dual a)).cost
    (P.point a).order (P.point (P.dual a)).order outerTime

theorem single_box (loc : P.Local g pos t) (odd : P.parity a = true)
    (R : Spatial ≃ₗᵢ[ℝ] Spatial) (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • (m.tr 1).orbit
        ((P.point a).block 1) (merge (0,R y))‖ ≤ singleCost P a * √(b 0 * b 1 * b 2) := by
  let B := lineOperator g pos (P.point a) (timeBump outerTime)
  have adj (x) : (B x).dagger.act =
      (Chart.line x).smear g pos (P.point (P.dual a)) (timeBump outerTime) :=
    (B x).pair.unique (bump_line_pair g pos P a x outerTime)
  refine local_box g pos (A := P.point a) (A' := P.point (P.dual a)) (R := 1)
    (x := fun y => merge (0,R y)) (B := B) (b := outerTime)
    (merge.continuous.comp (continuous_const.prodMk R.continuous)) outer_short
    (fun _ => rfl) adj ?_ b hb
  intro z y sep
  rw [adj]
  have h := time_line_local g pos t P loc (diamond_open _ _) (diamond_open _ _)
    (apart_at_zero R sep) (P.dual a) a _ _ _ _
    (bump_diamond outerTime _) (bump_diamond outerTime _)
  rw [P.parity_dual,odd] at h
  exact h

include unit mul strong cov in
theorem single (loc : P.Local g pos t) (odd : P.parity a = true)
    (l : ℕ) (hn : ‖n‖ = 1)
    (wt : pointWeight (fun z q => T (Compose.spinBoost z q)) n ((l:ℝ)+1/2) (P.point a))
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L) :
    ‖operatorTest m u f ((P.point a).block u)‖ ≤ (L * singleCost P a * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) :=
  single_test g pos T unit mul strong cov _ l hn wt f hu hρ hk small cost
    (cost_nonneg _ _ _ _ _ _) (single_box g pos loc odd)

#print axioms XuGap.EnergyUnits.outer_short
#print axioms XuGap.EnergyUnits.single_box
#print axioms XuGap.EnergyUnits.single
end EnergyUnits
end XuGap
