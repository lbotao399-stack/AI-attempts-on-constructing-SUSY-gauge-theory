import XuGap.EnergyTower
import XuGap.WeakVariation
import XuGap.SmoothInput
import XuGap.SliceMove

/-!
# Recover both register estimates from an invariant smooth domain

Apply the closed tower theorem twice. Apply it first to the original
field, then to the product of the shifted energy power and the field.
The second application controls all output bands at the same time.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace

namespace SectorGap.Register

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H)

def piece (j : ℕ) (v : H) : S.resolution.smooth :=
  ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩

theorem cut_piece (j n : ℕ) (hn : 0 < n) (v : H) :
    S.cut n (S.resolution.band j v) =
      if j < n then S.resolution.band j v else 0 := by
  rw [S.intervals n hn,UnitResolution.slice,ContinuousLinearMap.sum_apply]
  simp [S.resolution.diagonal]

theorem piece_norm (j : ℕ) (v : H) : ‖piece S j v‖ ≤ ‖v‖ := by
  change ‖S.resolution.band j v‖ ≤ ‖v‖
  simpa only [one_mul] using
    (S.resolution.band j).le_of_opNorm_le (S.resolution.contract j) v

def col (F : CoreField S.resolution.smooth) (j : ℕ) : H →L[ℂ] H :=
  F.inputOp (↑(j+1 : ℕ)) * S.resolution.band j

theorem col_value (F : CoreField S.resolution.smooth) (j : ℕ) (v : H) :
    col S F j v = (F.act (piece S j v) : H) := by
  have he : (S.input (↑(j+1 : ℕ))).includeBand (S.resolution.band j v) = piece S j v :=
    Subtype.ext ((cut_piece S j (j+1) (Nat.succ_pos _) v).trans (if_pos j.lt_succ_self))
  rw [col,ContinuousLinearMap.mul_apply,F.input_value,he]

theorem col_right (F : CoreField S.resolution.smooth) (j : ℕ) (v : H) :
    col S F j (S.resolution.band j v) = col S F j v := by
  simp only [col,ContinuousLinearMap.mul_apply,S.resolution.diagonal,if_true]

variable {S} {L ι : Type} [Group L] [TopologicalSpace L]
  (Z : ContinuumSector S L ι)

theorem shift_cut {E : ℝ} (hE : 0 ≤ E) (x : S.resolution.smooth) (hx : S.cut E x = x) :
    S.cut E (Z.fields.susy.shiftEnergy x) = (Z.fields.susy.shiftEnergy x : H) ∧
    ‖Z.fields.susy.shiftEnergy x‖ ≤ (1+E)*‖x‖ := by
  simp only [Superalgebra.shiftEnergy,LinearMap.add_apply,Module.End.one_apply]
  constructor
  · simp only [Submodule.coe_add,map_add,Z.energy.reduce E hE]
    have hi : (⟨S.cut E x,Z.energy.domain E hE x⟩ : S.resolution.smooth) = x := Subtype.ext hx
    rw [hi,hx]
  · rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (Z.energy.low E hE x hx))

theorem shift_cost {E : ℝ} (hE : 0 ≤ E) (x : S.resolution.smooth) (hx : S.cut E x = x)
    (m : ℕ) : ep Z.fields.susy.shiftEnergy m x ≤ (1+E)^m * ‖x‖ := by
  induction m generalizing x with
  | zero => simp [ep_zero]
  | succ m ih =>
    rw [ep_succ,pow_succ,mul_assoc]
    exact (ih _ (shift_cut Z hE x hx).1).trans
      (mul_le_mul_of_nonneg_left (shift_cut Z hE x hx).2 (by positivity))

theorem piece_cost (j m : ℕ) (v : H) :
    ep Z.fields.susy.shiftEnergy m (piece S j v) ≤ 2^m*(1+(j:ℝ))^m*‖v‖ := by
  have hv : S.cut (↑(j+1 : ℕ)) (piece S j v) = (piece S j v : H) :=
    (cut_piece S j (j+1) (Nat.succ_pos _) v).trans (if_pos j.lt_succ_self)
  refine (shift_cost Z (Nat.cast_nonneg _) _ hv m).trans ?_
  rw [← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]) _) (piece_norm S j v)
      (norm_nonneg _) (by positivity)

private theorem power_symm (r : ℕ) :
    (Z.fields.susy.shiftEnergy ^ r).IsSymmetric := by
  have h : Z.fields.susy.shiftEnergy.IsSymmetric := by
    intro x y
    simp only [Superalgebra.shiftEnergy,LinearMap.add_apply,Module.End.one_apply,
      inner_add_left,inner_add_right,Z.symmetric 0 x y]
  induction r with
  | zero => intro x y; simp
  | succ r ih =>
    intro x y
    calc
      _ = ⟪Z.fields.susy.shiftEnergy ((Z.fields.susy.shiftEnergy ^ r) x),y⟫_ℂ := by
        rw [pow_succ',Module.End.mul_apply]
      _ = ⟪x,(Z.fields.susy.shiftEnergy ^ r) (Z.fields.susy.shiftEnergy y)⟫_ℂ := by rw [h,ih]
      _ = _ := by rw [pow_succ,Module.End.mul_apply]

def power (r : ℕ) : CoreField S.resolution.smooth :=
  ⟨Z.fields.susy.shiftEnergy ^ r,Z.fields.susy.shiftEnergy ^ r,power_symm Z r⟩

theorem output_cost (r : ℕ) (F : CoreField S.resolution.smooth) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j : ℕ, ∀ v : H,
      ep Z.fields.susy.shiftEnergy r (F.act (piece S j v)) ≤ C * (1+(j:ℝ))^m * ‖v‖ := by
  obtain ⟨m,c,hc,h⟩ := S.resolution.field_order Z.fields.susy Z.energy S.intervals
    ((power Z r).product F)
  refine ⟨m,c*2^m,by positivity,fun j v => ?_⟩
  rw [mul_assoc c,mul_assoc c]
  exact (h (piece S j v)).trans (mul_le_mul_of_nonneg_left (piece_cost Z j m v) hc)

#print axioms SectorGap.Register.piece_cost
#print axioms SectorGap.Register.output_cost

end SectorGap.Register
