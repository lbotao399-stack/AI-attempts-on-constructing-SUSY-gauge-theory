import HeatOPE
import XuGap.WilsonWord

/-!
# Reading a doubly weighted operator on every sharp band of the original measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def undoWeight (l : ℕ) (d : ℝ) (p : FourMomentum) : ℂ :=
  if p.1 ≤ d then ↑((1 + max p.1 0)^l) else 0

theorem undo_weight_bound (l : ℕ) {d : ℝ} (hd : 0 ≤ d) (p : FourMomentum) :
    ‖undoWeight l d p‖ ≤ (1+d)^l := by
  by_cases h : p.1 ≤ d
  · have a := le_max_right p.1 0
    rw [undoWeight,if_pos h,Complex.norm_real,Real.norm_of_nonneg (by positivity :
      0 ≤ (1 + max p.1 0)^l)]
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (max_le h hd) 1) l
  rw [undoWeight,if_neg h,norm_zero]
  positivity

theorem undo_weight_symbol (l : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    BoundedSymbol (undoWeight l d) :=
  ⟨by
    unfold undoWeight
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (by fun_prop) measurable_const, _, undo_weight_bound l hd⟩

def undoBand (S : JointSpectrum H) (l : ℕ) (d : ℝ) := S.read (undoWeight l d)

def weightedCut (S : JointSpectrum H) (l : ℕ) (d : ℝ) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (undoBand S l d) (undoBand S l d)

theorem weighted_cut_price (S : JointSpectrum H) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ‖weightedCut S l d‖ ≤ (1+d)^(l+l) := by
  have h : ‖undoBand S l d‖ ≤ (1+d)^l :=
    S.cost (undo_weight_symbol _ hd) _ (undo_weight_bound _ hd)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  change ‖undoBand S l d * X * undoBand S l d‖ ≤ _
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) h (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_add]
  ring

omit [CompleteSpace H] in
theorem undo_damp (S : JointSpectrum H) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    undoBand S l d * heatDamp S l = S.cut d ∧ heatDamp S l * undoBand S l d = S.cut d := by
  have h := undo_weight_symbol l hd
  have k := heat_weight_symbol l
  rw [undoBand,heatDamp,JointSpectrum.cut,← S.mul h k,← S.mul k h]
  constructor <;> apply congrArg S.read <;> funext p <;>
    by_cases e : p.1 ≤ d <;> have a := le_max_right p.1 0 <;>
    have z : (↑((1+max p.1 0)^l) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity) <;>
    simp only [undoWeight,heatWeight,energySymbol,if_pos,e,if_neg,not_false_eq_true,
      Complex.ofReal_inv,mul_inv_cancel₀ z,inv_mul_cancel₀ z,zero_mul,mul_zero]

omit [CompleteSpace H] in
theorem undo_supported (S : JointSpectrum H) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    undoBand S l d * S.cut d = undoBand S l d ∧
    S.cut d * undoBand S l d = undoBand S l d := by
  have h := undo_weight_symbol l hd
  have k := energySymbol_bounded d
  rw [undoBand,JointSpectrum.cut,← S.mul h k,← S.mul k h]
  constructor <;> apply congrArg S.read <;> funext p <;>
    by_cases e : p.1 ≤ d <;> simp [undoWeight,energySymbol,e]

theorem weighted_cut_recover {R : ℝ → ℝ → H →L[ℂ] H} {b : ℕ} {t : ℝ}
    {Y : H →L[ℂ] H} (hc : heatCompatible S R) (ht : 0 ≤ t)
    (hy : Tendsto (heatSequence S R b t) atTop (𝓝 Y)) {d : ℝ} (hd : 0 < d) :
    weightedCut S (b+1) d Y = R t d := by
  let D := undoBand S (b+1) d
  obtain ⟨h,k⟩ := undo_supported S (b+1) hd.le
  obtain ⟨u,v⟩ := undo_damp S (b+1) hd.le
  change D * Y * D = _
  calc
    _ = D * (S.cut d * Y * S.cut d) * D := by
      rw [← mul_assoc,← mul_assoc,h,mul_assoc _ (S.cut d) D,k]
    _ = S.cut d * R t d * S.cut d := by
      rw [heat_cut_limit hc ht hy hd,← mul_assoc,← mul_assoc,u,mul_assoc _ (heatDamp S (b+1)) D,v]
    _ = R t d := hc t ht d d hd le_rfl

theorem weighted_cut_unique (S : JointSpectrum H) (l : ℕ) {X Y : H →L[ℂ] H}
    (eq : ∀ d, 0 < d → weightedCut S l d X = weightedCut S l d Y) : X = Y := by
  apply heat_unique S
  intro d hd
  obtain ⟨h,k⟩ := undo_damp S l hd.le
  have e := congrArg (fun U => heatDamp S l * U * heatDamp S l) (eq d hd)
  simp only [weightedCut,ContinuousLinearMap.mulLeftRight_apply] at e
  rw [← mul_assoc,← mul_assoc,k,mul_assoc _ (undoBand S l d) (heatDamp S l),h,← mul_assoc (heatDamp S l),
    ← mul_assoc (heatDamp S l),k,mul_assoc _ (undoBand S l d) (heatDamp S l),h] at e
  exact e

#print axioms XuGap.EnergyUnits.undo_weight_bound
#print axioms XuGap.EnergyUnits.undo_weight_symbol
#print axioms XuGap.EnergyUnits.weighted_cut_price
#print axioms XuGap.EnergyUnits.undo_damp
#print axioms XuGap.EnergyUnits.undo_supported
#print axioms XuGap.EnergyUnits.weighted_cut_recover
#print axioms XuGap.EnergyUnits.weighted_cut_unique

end EnergyUnits
end XuGap
