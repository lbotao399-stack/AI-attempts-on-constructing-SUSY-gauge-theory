import ShortLift

/-!
# A periodic smooth finite partition with no boundary omission
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}

structure Cover (ρ : ℝ) where
  pos : 0 < ρ
  small : ρ < 1/2
  centers : Finset MagCoord
  inside : ∀ y, ∃ x ∈ centers, 0 < cellBump ρ x y

theorem cover_exists (p : 0 < ρ) (r : ρ < 1/2) : Nonempty (Cover ρ) := by
  obtain ⟨t,h⟩ := chart_cover p r
  exact ⟨⟨p,r,t,h⟩⟩

def Cover.denom (a : Cover ρ) (y : MagCoord) := ∑ x ∈ a.centers, cellBump ρ x y

def Cover.piece (a : Cover ρ) (x y : MagCoord) := cellBump ρ x y / a.denom y

variable (a : Cover ρ)

theorem cover_positive (y : MagCoord) : 0 < a.denom y :=
  sum_pos' (fun x _ => cell_weight ρ x y) (a.inside y)

theorem piece_unit (x : MagCoord) (h : x ∈ a.centers) (y : MagCoord) :
    0 ≤ a.piece x y ∧ a.piece x y ≤ 1 := by
  refine ⟨div_nonneg (cell_weight _ _ _) (cover_positive a y).le,?_⟩
  exact (div_le_one (cover_positive a y)).mpr
    (single_le_sum (f := fun t => cellBump ρ t y) (fun t _ => cell_weight _ _ _) h)

theorem piece_smooth (x : MagCoord) : ContDiff ℝ ∞ (a.piece x) :=
  (cell_smooth _ _).div (ContDiff.sum fun _ _ => cell_smooth _ _) (fun y => (cover_positive a y).ne')

theorem piece_periodic (x : MagCoord) : isPeriodic (a.piece x) := by
  intro y z
  unfold Cover.piece Cover.denom
  simp only [cell_periodic ρ _ y z]

theorem piece_sum (y : MagCoord) : ∑ x ∈ a.centers, a.piece x y = 1 := by
  simp only [Cover.piece,← Finset.sum_div]
  exact div_self (cover_positive a y).ne'

theorem piece_short (b : y ∈ tsupport (a.piece x)) : ∃! z, liftBox ρ x y z := by
  have h : tsupport (a.piece x) ⊆ tsupport (cellBump ρ x) := by
    apply closure_mono
    intro t e z
    exact e (by rw [Cover.piece,show cellBump ρ x t = 0 from z,zero_div])
  obtain ⟨z,c⟩ := cell_support a.pos a.small (h b)
  exact ⟨z,c,fun _ t => unique_lift a.small t c⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_exists
#print axioms XuGap.MagneticGrid.cover_positive
#print axioms XuGap.MagneticGrid.piece_unit
#print axioms XuGap.MagneticGrid.piece_smooth
#print axioms XuGap.MagneticGrid.piece_periodic
#print axioms XuGap.MagneticGrid.piece_sum
#print axioms XuGap.MagneticGrid.piece_short
