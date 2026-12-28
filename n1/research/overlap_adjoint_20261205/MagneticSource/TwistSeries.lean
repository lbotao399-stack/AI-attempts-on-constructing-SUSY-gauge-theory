import TwistCar

/-!
# Vacuum interaction series with an explicit positive margin
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis Slot)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

open Filter Topology
variable {P : WordSum n}

def vacuumPart (Z : Reading d m) (P : WordSum n) (l : ℕ) : ℂ :=
  wordRead Z [] (wordUnit n ++ extraSeries P l)

theorem vacuum_split (r : FlatControl d D) (o : Ordered Z) (P : WordSum n) (l : ℕ) :
    vacuumPart Z P l = Z.D.det + wordRead Z [] (extraSeries P l) := by
  rw [vacuumPart,wordRead_add]
  simp [wordUnit,wordRead,flat_empty r.floor o]

theorem vacuum_part_gap (r : FlatControl d D) (o : Ordered Z)
    (b : wordCost (vacuumRadius d D) P ≤ 1/4) (l : ℕ) :
    flatVolume n/2 ≤ (vacuumPart Z P l).re := by
  have x := determinant_nonnegative o
  have a := (vacuum_sum r o (extraSeries P l)).trans
    (mul_le_mul_of_nonneg_left (extra_cost (vacuumRadius_pos r) P (b.trans (by norm_num)) l) x)
  have h := flat_ordered r.floor o
  rw [vacuum_split r o,Complex.add_re]
  linarith only [h.2.2,a,mul_le_mul_of_nonneg_left b x,
    (neg_le_abs (wordRead Z [] (extraSeries P l)).re).trans (Complex.abs_re_le_norm _)]

theorem vacuum_converges (r : FlatControl d D) (o : Ordered Z)
    (b : wordCost (vacuumRadius d D) P ≤ 1/4) :
    ∃ y, Tendsto (vacuumPart Z P) atTop (𝓝 y) ∧ flatVolume n/2 ≤ y.re := by
  have a : CauchySeq (vacuumPart Z P) := by
    refine cauchySeq_of_le_geometric (1/2) Z.D.det.re (by norm_num) (fun k => ?_)
    rw [dist_comm,dist_eq_norm,vacuumPart,vacuumPart,extraSeries,←List.append_assoc,
      wordRead_add,add_sub_cancel_left]
    exact (vacuum_sum r o (seriesPart P k)).trans
      (mul_le_mul_of_nonneg_left (part_bound (vacuumRadius_pos r)
        (b.trans (by norm_num)) k) (determinant_nonnegative o))
  obtain ⟨y,h⟩ := cauchySeq_tendsto_of_complete a
  exact ⟨y,h,ge_of_tendsto ((Complex.continuous_re.tendsto y).comp h)
    (Eventually.of_forall (vacuum_part_gap r o b))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_split
#print axioms XuGap.MagneticGrid.vacuum_part_gap
#print axioms XuGap.MagneticGrid.vacuum_converges
