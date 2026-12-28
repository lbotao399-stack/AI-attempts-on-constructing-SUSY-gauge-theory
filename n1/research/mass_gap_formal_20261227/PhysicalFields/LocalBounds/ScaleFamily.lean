import LocalBounds.UnitLocal

/-!
# Separated fields on a common domain across all unit changes

The choice of a total order and a total bound involves the two fixed
labels only. The normalized separation z and scale r do not enter them.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} (loc : F.Local g pos t)
    {a : Bool → Λ} {Δ C : Bool → ℝ} {d : ℕ}
    (low : ∀ i, pointLow (F.point (a i)) (Δ i) (C i))
    (cap : ∀ i, Δ i ≤ d) {w : Momentum} (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {z : ℝ} (hz : 1 ≤ z) (hr : 1 ≤ r)

def Compose.scaleOrder (F : PointFamily m Λ) (a : Bool → Λ) (d : ℕ) :=
  ∑ i, (d + (F.point (a i)).order)

def Compose.scaleCost (F : PointFamily m Λ) (a : Bool → Λ) (C : Bool → ℝ) (d : ℕ) :=
  ∑ i, (C i + (F.point (a i)).cost) * 2^(d + (F.point (a i)).order)

theorem Compose.scale_order (i : Bool) :
    (unitPoint (low i) (cap i) hr).order ≤ scaleOrder F a d :=
  Finset.single_le_sum (fun k _ => Nat.zero_le (d + (F.point (a k)).order)) (Finset.mem_univ i)

theorem Compose.scale_cost (i : Bool) :
    Chart.cost (unitPoint (low i) (cap i) hr) ≤ scaleCost F a C d :=
  Finset.single_le_sum (fun k _ => Chart.cost_nonneg (unitPoint (low k) (cap k) hr))
    (Finset.mem_univ i)

local notation "unitG" => unitGenerators g (zero_lt_one.trans_le hr)
local notation "unitP" => unit_positive s (zero_lt_one.trans_le hr) pos

def Compose.scaleFamily : SeparatedFields Bool (unitSector s (zero_lt_one.trans_le hr)).pieces
    (scaleOrder F a d) (scaleCost F a C d) outerTime where
  field i := relaxTime (Temporal.atPoint unitG unitP (unitPoint (low i) (cap i) hr)
    (sitePosition w z i)) (scale_order low cap hr i) (scale_cost low cap hr i)
  odd i := F.parity (a i)
  spectral i := Temporal.atPoint_spectral unitG unitP (unitPoint (low i) (cap i) hr) (sitePosition w z i)
  commute i k hik p q hp hq := unit_local g pos loc (low i) (low k) (cap i) (cap k) hr
    (diamond_open _ _) (diamond_open _ _) (site_separation hw hu hz hik)
    _ _ p q (outer_time_inside _ hp) (outer_time_inside _ hq)

def Compose.scaleAverage (j : ℕ) : SeparatedFields Bool (unitSector s (zero_lt_one.trans_le hr)).pieces
    (scaleOrder F a d) (scaleCost F a C d) outerTime where
  field i := relaxTime (Temporal.atPoint unitG unitP
    (timePoint unitG unitP (unitPoint (low i) (cap i) hr) _ (site_mass j))
    (sitePosition w z i)) (scale_order low cap hr i) (scale_cost low cap hr i)
  odd i := F.parity (a i)
  spectral i := Temporal.atPoint_spectral unitG unitP
    (timePoint unitG unitP (unitPoint (low i) (cap i) hr) _ (site_mass j)) (sitePosition w z i)
  commute i k hik p q hp hq := time_pair_commute unitG unitP
    (unitPoint (low i) (cap i) hr) _ (unitPoint (low k) (cap k) hr) _ (site_mass j)
    (site_mass j) (sitePosition w z i) (sitePosition w z k) p q
    (F.parity (a i)) (F.parity (a k)) fun u hpu v hqv =>
      unit_local g pos loc (low i) (low k) (cap i) (cap k) hr (diamond_open _ _)
        (diamond_open _ _) (site_separation hw hu hz hik) _ _ _ _
        (double_time_inside _ j hp u hpu) (double_time_inside _ j hq v hqv)

theorem Compose.scale_average (j : ℕ) (i : Bool) :
    TimeAverageOf ((scaleAverage g pos loc low cap hw hu hz hr j).field i)
      ((scaleFamily g pos loc low cap hw hu hz hr).field i) (siteTest j) := by
  have h := dyadic_average unitG unitP (unitPoint (low i) (cap i) hr) (sitePosition w z i) innerTime j
  exact ⟨h.mass,h.flow,h.translate⟩

#print axioms XuGap.Compose.scale_order
#print axioms XuGap.Compose.scale_cost
#print axioms XuGap.Compose.scale_average
end XuGap
