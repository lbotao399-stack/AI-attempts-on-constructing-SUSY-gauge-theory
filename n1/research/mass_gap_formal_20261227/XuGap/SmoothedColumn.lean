import XuGap.UniformOrbit
import XuGap.TimeRegularization
import XuGap.EnergyEndpoint
import Mathlib.Analysis.PSeries

/-!
# The uniform orbit furnished by a preliminary time smoothing

The translated block with upper interval j and lower interval zero
has generator i j plus an operator of norm at most one. Three extra
time derivatives are sufficient for the closed-half-plane argument.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def centeredAction (j : ℕ) (A B : H →L[ℂ] H) :=
  timeAction 1 (A - (↑((j:ℝ)+1/2) : ℂ) • 1) (B - (↑((0:ℝ)+1/2) : ℂ) • 1)

theorem centeredAction_bound {j : ℕ} {A B : H →L[ℂ] H} (ha : UnitInterval A j)
    (hb : UnitInterval B (0:ℝ)) : ‖centeredAction j A B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  rw [centeredAction,timeAction_norm _ _ _ _ zero_le_one,one_mul,one_mul]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))).trans ?_
  linarith

theorem centeredAction_eq (j : ℕ) (A B U : H →L[ℂ] H) :
    blockGenerator j (centeredAction j A B) U = timeAction 1 A B U := by
  let a : ℂ := ↑((j:ℝ)+1/2)
  let b : ℂ := ↑((0:ℝ)+1/2)
  have hab : a-b = (j:ℂ) := by unfold a b; push_cast; ring
  have he : (A - a • 1) * U - U * (B - b • 1) = A*U - U*B - (j:ℂ) • U := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,← hab,sub_smul]
    abel
  change ((j:ℂ)*Complex.I) • U + (Complex.I * (↑(1:ℝ) : ℂ)) •
    ((A - a • 1) * U - U * (B - b • 1)) = (Complex.I * (↑(1:ℝ) : ℂ)) • (A*U - U*B)
  rw [he,Complex.ofReal_one,mul_one,smul_sub,smul_smul,mul_comm (j:ℂ)]
  abel

def columnCost (m : ℕ) (C : ℝ) (f : TimeTest) : ℝ :=
  3^(m+3) * weightIntegral (volume : Measure ℝ) * C * blockTest volume (1:ℝ) (m+3) f

theorem columnCost_nonneg (m : ℕ) {C : ℝ} (hc : 0 ≤ C) (f : TimeTest) :
    0 ≤ columnCost m C f :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg _)) hc)
    (apply_nonneg _ _)

theorem columnCost_sum (m : ℕ) (C : ℝ) (f : TimeTest) :
    Summable (fun j : ℕ => (1+(j:ℝ)) * (columnCost m C f / (1+j)^3)) := by
  have h : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  refine (h.mul_left (columnCost m C f)).congr (fun j => ?_)
  rw [add_comm (j:ℝ)]
  field_simp
  ring

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {m : ℕ} {C : ℝ} {E : EnergyPieces D H}

theorem TimeField.edge_motion (T : TimeField E m C) (j : ℕ) (t : ℝ) :
    HasDerivAt (T.block j 0)
      (blockGenerator j (centeredAction j (T.flow j) (T.flow 0)) (T.block j 0 t)) t := by
  rw [centeredAction_eq]
  have h := T.derivative j 0 t
  unfold HasLineDerivAt at h
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,smul_eq_mul,mul_one,add_zero] using h

variable [CompleteSpace H] {f : TimeTest} {S T : TimeField E m C}

theorem TimeAverageOf.column_decay (h : TimeAverageOf S T f) (j : ℕ) (t : ℝ) :
    ‖S.block j 0 t‖ ≤ columnCost m C f / (1+(j:ℝ))^3 := by
  rw [h.translate]
  let U := fun x => T.block j 0 (x+t)
  have hd (x : ℝ) : HasLineDerivAt ℝ U (timeAction 1 (T.flow j) (T.flow 0) (U x)) x 1 := by
    have h1 := T.derivative j 0 (x+t)
    unfold HasLineDerivAt at h1 ⊢
    convert h1 using 1
    funext s
    simp only [U,add_right_comm x _ t]
  have hc : Continuous U := (T.cont j 0).comp (continuous_id.add continuous_const)
  have h0 : UnitInterval (T.flow 0) 0 := by simpa using T.unit 0
  have he := unit_smear volume f (m+3) m (T.unit j) h0 hc
    (C := C) (fun x => by simpa using T.point j 0 (x+t)) hd
  rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg _),add_zero] at he
  refine he.trans_eq ?_
  unfold columnCost
  simp only [pow_add]
  field_simp
  ring

def prepareOrbit {ι : Type*} {R : ι → EnergyPieces D H}
    {A B : ∀ i, TimeField (R i) m C} (h : ∀ i, TimeAverageOf (A i) (B i) f)
    (hc : 0 ≤ C) : UniformOrbit ι (H →L[ℂ] H) where
  B i j := centeredAction j ((A i).flow j) ((A i).flow 0)
  bound i j := centeredAction_bound ((A i).unit j) (by simpa using (A i).unit 0)
  block i j := (A i).block j 0
  motion i := (A i).edge_motion
  cost j := columnCost m C f / (1+(j:ℝ))^3
  nonneg j := div_nonneg (columnCost_nonneg m hc f) (by positivity)
  point i := (h i).column_decay
  rapid := columnCost_sum m C f

#print axioms XuGap.centeredAction_bound
#print axioms XuGap.centeredAction_eq
#print axioms XuGap.columnCost_nonneg
#print axioms XuGap.columnCost_sum
#print axioms XuGap.TimeField.edge_motion
#print axioms XuGap.TimeAverageOf.column_decay

end XuGap
