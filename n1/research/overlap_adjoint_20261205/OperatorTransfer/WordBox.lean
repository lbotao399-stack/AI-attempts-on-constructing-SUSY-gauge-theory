import PhysicalPoly
import SingleBox
import LocalBounds.WordBoost
import LocalBounds.BracketBounds

/-!
# Uniform operator bound for the odd limit of complete words

The column estimate is used on each of the localized approximants.
Pass to the limit only on the compact energy band.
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

variable {A : Ops D} {W : ℕ → Ops D} {M R : ℝ} {d : ℕ}

theorem cut_units (s : Sector D) (hr : 0 < r) (he : 0 < e) (A : Ops D) :
    cutAt (sector s hr) e A = cutAt s (e/r) A := by
  rw [cutAt,cutAt,dif_pos he,dif_pos (div_pos he hr)]
  rfl

theorem word_units (s : Sector D) (hr : 0 < r) (he : 0 < e) (W : ℕ → Ops D) :
    wordValue (sector s hr) W e = wordValue s W (e/r) := by
  simp only [wordValue,cut_units s hr he]

theorem actual_box (loc : P.Local g pos t) (hr : 0 < r) (h : cutGrowth (sector s hr) A M d)
    (localA : LinePoly P g pos (diamond 0 (r*R)) true A)
    (Q : Spatial ≃ₗᵢ[ℝ] Spatial) (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • ((motion m hr).tr 1).orbit
        (cutAt (sector s hr) 1 A) (merge (0,Q y))‖ ≤
      localityCost (2*(R+1)) M M d d outerTime * √(b 0 * b 1 * b 2) := by
  let B := lineOperator (generators g hr) (positive hr pos) (actualPoint h) (timeBump outerTime)
  have adj := actual_dagger (generators g hr) (positive hr pos) h outerTime
  rw [← word_point_block (fixed_word h) 0 zero_lt_one]
  refine local_box (generators g hr) (positive hr pos) (A := actualPoint h)
    (A' := actualPoint (growth_dagger h)) (R := 2*(R+1))
    (x := fun y => merge (0,Q y)) (B := B) (b := outerTime)
    (merge.continuous.comp (continuous_const.prodMk Q.continuous)) outer_short
    (fun _ => rfl) adj ?_ b hb
  intro z y sep
  dsimp only [B]
  rw [adj]
  exact actual_commute (generators g hr) (positive hr pos) (growth_dagger h) h
    (merge (0,Q z)) (merge (0,Q y)) (timeBump outerTime) (timeBump outerTime) true true
    (fun _ ha _ hb => poly_crossing g pos loc hr localA Q sep (outer_support ha) (outer_support hb))

theorem word_box (loc : P.Local g pos t) (hr : 0 < r)
    (h : wholeBounds (sector s hr) W M d)
    (poly : ∀ i, LinePoly P g pos (diamond 0 (r*R)) true (W i))
    (Q : Spatial ≃ₗᵢ[ℝ] Spatial) (b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • ((motion m hr).tr 1).orbit
        ((limitPoint (motion m hr) h).block 1) (merge (0,Q y))‖ ≤
      localityCost (2*(R+1)) M M d d outerTime * √(b 0 * b 1 * b 2) := by
  have h₀ := column_convergence ((motion m hr).tr 1) (fun y => merge (0,Q y))
    _ (boxKernel_integrable spatialKernel hb 0).1
    (merge.continuous.comp (continuous_const.prodMk Q.continuous))
    (limit_point_block (motion m hr) h zero_lt_one)
  apply le_of_tendsto h₀.norm
  filter_upwards with i
  exact actual_box g pos loc hr (M := M) (d := d)
    ⟨h.1,fun e he => (h.2 e he).2 i⟩ (poly i) Q b hb

include unit mul strong cov in
theorem odd_word (loc : P.Local g pos t) (hr : 0 < r)
    (h : wholeBounds (sector s hr) W M d)
    (poly : ∀ i, LinePoly P g pos (diamond 0 (r*R)) true (W i))
    (l : ℕ) (hn : ‖n‖ = 1) (wt : wordBoost T n ((l:ℝ)+1/2) W)
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u/r*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L) :
    ‖operatorTest m (u/r) f (wordValue s W (u/r))‖ ≤
      (L * localityCost (2*(R+1)) M M d d outerTime * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) := by
  rw [← word_units s hr hu.1,wordValue,limit_point_value (motion m hr) h hu.1]
  exact tested g pos T unit mul strong cov hr _ l hn (word_weight T _ h wt) f hu hρ hk
    small cost (cost_nonneg _ _ _ _ _ _) (word_box g pos loc hr h poly)

#print axioms XuGap.EnergyUnits.cut_units
#print axioms XuGap.EnergyUnits.word_units
#print axioms XuGap.EnergyUnits.actual_box
#print axioms XuGap.EnergyUnits.word_box
#print axioms XuGap.EnergyUnits.odd_word
end EnergyUnits
end XuGap
