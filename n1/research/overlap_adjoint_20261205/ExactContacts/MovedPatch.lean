import ExactContacts.PatchUniform
import ExactContacts.GaugeTube
import ExactContacts.HaarPacking

/-!
# Transported small balls in the physical link coordinates
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open MeasureTheory XuGap.MagneticGrid XuGap.ActualU1GaugeContinuityU01
open Marked
variable {n : ℕ} {r ε : ℝ} {V U W : Config n}

variable (h : t ∈ Icc (1/4:ℝ) 1) (e : r ≤ 1/4)
include h e

theorem moved_near (V : Config n) (a : U ∈ patch 1 r)
    (b : W ∈ patch (transport V t U) ε) (w : ε ≤ r) : W ∈ patch V (4*r) := by
  rw [patch_mem]
  intro i
  have j := patch_unit a i
  have y := move_distance h (le_trans j.le e)
  have p : ‖fundamental (transport V t U i)-fundamental (V i)‖ < 3*r := by
    have k := chord_right (V i) 1 (move (U i) t)
    rw [one_mul,fund_one,norm_sub_rev (fundamental (V i))] at k
    exact k.le.trans_lt (y.trans_lt (by linarith))
  have u := (patch_mem _ _ _).mp b i
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt ((add_lt_add u p).trans_le
    (by linarith))

def sourceBall (V W : Config n) (t ε : ℝ) :=
  {U | W ∈ patch (transport V t U) ε}

theorem moved_fibres (a : U ∈ patch 1 r) (b : W ∈ patch 1 r)
    {Y : Config n} (u : U ∈ sourceBall V Y t ε) (v : W ∈ sourceBall V Y t ε) :
    U ∈ patch W (16*ε) := by
  rw [patch_mem]
  intro i
  have c := (chord_price h ((patch_unit a i).le.trans e) ((patch_unit b i).le.trans e)).1
  have s := (patch_mem _ _ _).mp (show Y ∈ patch (transport V t U) ε from u) i
  have q := (patch_mem _ _ _).mp (show Y ∈ patch (transport V t W) ε from v) i
  rw [← chord_right (V i) (move (U i) t) (move (W i) t)] at c
  rw [norm_sub_rev] at s
  refine c.trans_lt ?_
  change 8 * ‖fundamental (transport V t U i) - fundamental (transport V t W i)‖ < _
  have j := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add s q)
  linarith only [j]

end ExactContacts.Radial
