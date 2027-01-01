import ChargeLimit.Brillouin.Labels
import ChargeLimit.Brillouin.Zone

/-! A translation by half a mesh when N is odd is part of the change of variables. The limiting cube itself stays fixed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}
open Propagator (label)
open FiniteScreen (near center_eq centers_int centers_sum)
variable {i : Fin 4} {z : ℤ}

def tile := {p : Space | ∀ i, -(1/2) ≤ p i ∧ p i < 1/2}

lemma tile_meas : MeasurableSet tile := by
  simp only [tile,Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (by fun_prop : Measurable (fun p : Space => p i))).inter
      (measurableSet_lt (by fun_prop : Measurable (fun p : Space => p i)) measurable_const)

lemma subset : tile ⊆ closedCube :=
  fun _ h i => abs_le.mpr ⟨(h i).1,(h i).2.le⟩

def offset (N : ℕ+) : Space :=
  WithLp.toLp 2 (fun _ => (N.val:ℝ)/2 - side N)

lemma offset_norm (N : ℕ+) : ‖offset N‖ ≤ 1 := by
  have hl : (2:ℝ) * (side N:ℝ) ≤ N.val := by
    exact_mod_cast (show 2 * side N ≤ N.val by unfold side; omega)
  have hh : (N.val:ℝ) ≤ 2 * (side N:ℝ) + 1 := by
    exact_mod_cast (show (N.val:ℤ) ≤ 2 * side N + 1 by unfold side; omega)
  exact radius (fun _ => abs_le.mpr
    (show -(1/2) ≤ (N.val:ℝ)/2 - side N ∧ _ by
      change _ ∧ (N.val:ℝ)/2 - side N ≤ 1/2
      constructor <;> linarith only [hl,hh]))

def place (N : ℕ+) (p : Space) := (N.val:ℝ) • p + offset N

theorem tile_eq (N : ℕ+) (p : Space) : place N p ∈ boxes N ↔ p ∈ tile := by
  rw [membership,tile,mem_setOf_eq]
  refine forall_congr' fun i => ?_
  change -(side N:ℝ) ≤ (N.val:ℝ)*p i + (N.val/2-(side N:ℝ)) ∧
      (N.val:ℝ)*p i + (N.val/2-(side N:ℝ)) < (N.val:ℝ)-side N ↔ _
  have h := period_pos N
  have hl : (N.val:ℝ)*(-(1/2:ℝ)) ≤ N.val * p i ↔ -(1/2) ≤ p i := mul_le_mul_iff_right₀ h
  have hu : (N.val:ℝ)*p i < (N.val:ℝ) * (1/2) ↔ p i < 1/2 := mul_lt_mul_iff_right₀ h
  rw [← hl,← hu]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith only [ha,hb]

end ChargeLimit.Brillouin
