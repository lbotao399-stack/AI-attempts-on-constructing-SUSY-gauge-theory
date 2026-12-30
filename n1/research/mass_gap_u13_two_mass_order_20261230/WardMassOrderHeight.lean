import XuGap.WardMassOrderPile
import XuGap.WardResolventRadius

/-!
# The fourth power of the original density at a prescribed positive squared mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) {v : ℝ}

def weight (β v : ℝ) (U : Config n) := density β (Real.sqrt v) U

theorem weight_cont (v : ℝ) (e : Even n) :
    Continuous (weight (n := n) β v) :=
  density_continuous _ _ e

theorem weight_nn (e : Even n) (hv : 0 < v) : 0 ≤ weight β v U :=
  density_sign _ _ e (Real.sqrt_pos.mpr hv) _

theorem root_eq (hv : 0 < v) (hv' : v < 1) :
    WardGram.testMass 0 (probe v) = Real.sqrt v := by
  have h := exact_mass 0 (probe v)
  rw [exact_mix hv hv'] at h
  norm_num at h
  exact (Real.sqrt_sq (show 0 ≤ WardGram.testMass 0 (probe v) from Real.sqrt_nonneg _)).symm.trans
    (congrArg Real.sqrt h)

theorem weight_four (e : Even n) (hv : 0 < v) (hv' : v < 1) :
    weight β v U ^ 4 =
      gaugeDensity β U ^ 4 * pile (WardGram.levels (WardGram.kernel U 0)) v := by
  have h : weight β v U = gaugeDensity β U *
      ordinary (WardGram.kernel U 0) (probe v) := by
    rw [weight,← root_eq hv hv',ordinary,Fintype.card_fin,
      ← mul_div_assoc,← WardGram.density,shift_density β U _ _ e,
      mul_div_cancel_left₀ _ (factor_pos _ _).ne']
  rw [h, mul_pow, ordinary_power,exact_mix hv hv']
  rfl

#print axioms XuGap.WardMassOrder.weight
#print axioms XuGap.WardMassOrder.weight_cont
#print axioms XuGap.WardMassOrder.weight_nn
#print axioms XuGap.WardMassOrder.root_eq
#print axioms XuGap.WardMassOrder.weight_four

end XuGap.WardMassOrder
