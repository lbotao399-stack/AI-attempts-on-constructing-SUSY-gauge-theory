import XuGap.SeaSizes

/-!
# Display bounds on the admitted set

The high selector uses a whole singular space at once. Error is
summed over the actual finite set of source labels, not a sum over
lattice modes, blocks, or gauge draws.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (p : Sizes)

def Experiment.change (i : I) (z : Ω) :=
  jump (S.D.link z) (S.diff i z) S.m

theorem Experiment.change_pos (i : I) (z : Ω) : 0 ≤ S.change i z :=
  jump_nonneg _ _ _

def Sizes.factor := 2 * p.L * p.A

theorem Sizes.factor_nonneg : 0 ≤ p.factor :=
  mul_nonneg (mul_nonneg (by norm_num) p.cap) p.radius

variable [Fintype I]

def Experiment.error (z : Ω) := p.factor * ∑ i, S.change i z

theorem Experiment.error_nonneg (z : Ω) : 0 ≤ S.error p z :=
  mul_nonneg p.factor_nonneg (Finset.sum_nonneg fun i _ => S.change_pos i z)

theorem Experiment.change_le (i : I) (z : Ω) :
    S.change i z ≤ ∑ j, S.change j z :=
  Finset.single_le_sum (f := fun j => S.change j z)
    (fun j _ => S.change_pos j z) (Finset.mem_univ i)

variable {S p} {z : Ω} (F : S.Fits p z)

theorem Experiment.Fits.change_cost (F : S.Fits p z) (i j : I) :
    p.L * (S.change i z * len (S.r j z) + S.change j z * len (S.t i z)) ≤ S.error p z := by
  have hp := Finset.sum_nonneg (s := Finset.univ)
    (f := fun k => S.change k z) (fun k _ => S.change_pos k z)
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (S.change_le i z) (F.physical j) (len_nonneg _) hp)
    (mul_le_mul (S.change_le j z) ((F.comparison i).trans p.nested) (len_nonneg _) hp))
    p.cap).trans_eq
  rw [Experiment.error,Sizes.factor]
  ring

include F

theorem Experiment.Fits.on_grid (hz : gaugeDensity S.β (S.D.link z) ≠ 0)
    (H : Heights (square (S.D.link z))) :
    (S.screen z H).Bounds p.M (S.error p z) p.δ := by
  have hh (i j : I) (x : ℝ) (hx : x ∈ H.points) :=
    F.high i j x (H.range x hx).1 (H.range x hx).2
  constructor <;> dsimp only [Experiment.screen]
  · intro i j
    apply (high_cost _ hz H S.pos S.small (S.r i z) (S.r j z) (S.fine i j) p.scale (S.w i j z) (hh i j)).trans
    refine le_trans ?_ (le_max_right 1 (p.γ⁻¹ * p.A^2))
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (F.physical i) (F.physical j) (len_nonneg _) p.radius)
      (inv_nonneg.mpr p.scale.le)
  · intro i j
    apply (high_cost _ hz H S.pos S.small (S.t i z) (S.t j z) (S.fine i j) p.scale (S.w i j z) (hh i j)).trans
    rw [Sizes.δ,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (F.comparison i) (F.comparison j) (len_nonneg _) p.reference)
      (inv_nonneg.mpr p.scale.le)
  · intro i j
    exact (change_both _ hz H S.pos S.small (S.r i z) (S.r j z) (S.t i z) (S.t j z)
      (S.fine i j) p.cap (S.w i j z)
      (fun x hx => F.peak i j x (H.range x hx).1 (H.range x hx).2)).trans (F.change_cost i j)

theorem Experiment.Fits.display (hz : gaugeDensity S.β (S.D.link z) ≠ 0) :
    (S.showAt z).Bounds p.M (S.error p z) p.δ := by
  rw [S.show_eq z hz]
  exact F.on_grid hz _

#print axioms XuGap.Measured.Sea.Experiment.change
#print axioms XuGap.Measured.Sea.Experiment.change_pos
#print axioms XuGap.Measured.Sea.Sizes.factor
#print axioms XuGap.Measured.Sea.Sizes.factor_nonneg
#print axioms XuGap.Measured.Sea.Experiment.error
#print axioms XuGap.Measured.Sea.Experiment.error_nonneg
#print axioms XuGap.Measured.Sea.Experiment.change_le
#print axioms XuGap.Measured.Sea.Experiment.Fits.change_cost
#print axioms XuGap.Measured.Sea.Experiment.Fits.on_grid
#print axioms XuGap.Measured.Sea.Experiment.Fits.display

end XuGap.Measured.Sea
