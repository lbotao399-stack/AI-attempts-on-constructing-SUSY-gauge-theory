import Su2Network.Cell

/-! Both endpoint orders of the physical average carry the same link labels and the literal factor one ninth. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def treeCost (s : ℝ) := 8 * 4^8 * cellCost s

theorem treeCost_pos (s : ℝ) : 0 < treeCost s :=
  mul_pos (by positivity) (cellCost_pos _)

variable [NeZero n] {d : Window}

def homeSite (y : Site (n*3)) := ((cells n).symm y).1
def originSite (x : Site n) := cells n (x,0)

theorem tree_rows (U : Config (n*3)) (y : Site (n*3)) (hs : chargeRate d.rate * d.radius ≤ 1/2)
    (hp : cellCost d.rate * d.radius ≤ 1) :
    Rows d (color (originSite (homeSite y))) (color (originSite (homeSite y)))
      (fun u => branch (move U u) y - branch (actual U) y) (treeCost d.rate * d.radius) := by
  let L := route (homeSite y) ((cells n).symm y).2
  have hh := path_cost U (homeSite y) L (route_cell _ _) hs hp
  have hl : L.length ≤ 8 := route_length _ _
  apply hh.mono
  rw [treeCost,mul_assoc _ (cellCost _)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (cellCost_pos _).le d.radius_pos.le)
  exact mul_le_mul (by exact_mod_cast hl) (pow_le_pow_right₀ (by norm_num) hl)
    (by positivity) (by norm_num)

def localFee (s b : ℝ) := Real.exp (s*8) * (‖(1/9:ℂ)‖ * b)

theorem localFee_nonneg (s : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ localFee s b := by
  unfold localFee
  positivity

theorem average_pair {F : Chart (n*3) → Matrix (Slot n) (Slot (n*3)) ℂ}
    {A : Chart (n*3) → Site (n*3) → ColorM} {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ y, Rows d (color (originSite (homeSite y))) (color (originSite (homeSite y)))
      (fun u => A u y) b)
    (hf : ∀ u i j, F u i j = if i.1 = homeSite j.1 ∧ i.2.1 = j.2.1 then
      (1/9:ℂ) * A u j.1 i.2.2 j.2.2 else 0) (i : Slot n) (j : Slot (n*3)) :
    Expands d (root i) (point j) (fun u => F u i j) (localFee d.rate b) ∧
    Expands d (point j) (root i) (fun u => F u i j) (localFee d.rate b) := by
  simp only [hf]
  split
  next he =>
    have hh := ((ha j.1).entry i.2.2 j.2.2).scale (1/9:ℂ)
    have ht := cell_distance (homeSite j.1) j.1 rfl
    unfold root point
    rw [he.1]
    constructor
    · apply reposition hh
      simpa [color,originSite] using ht
    apply reposition hh
    simpa [color,originSite,flip j.1 (cells n (homeSite j.1,0))] using ht
  exact ⟨(vanish _ _ _).mono (localFee_nonneg _ hb),(vanish _ _ _).mono (localFee_nonneg _ hb)⟩

end XuGap.Su2Construction.Network
end
