import HeatNet

/-!
# Disjoint physical energy slices exhaust the column, including atoms at the endpoints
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

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

variable {T : ℝ}
omit [CompleteSpace H] in
theorem heat_step (S : JointSpectrum H) (ht : 0 < T) (j : ℕ) :
    S.read (heatSlice T (j+1)) =
    S.cut ((1+((j+1:ℕ):ℝ))*T) - S.cut ((1+(j:ℝ))*T) := by
  rw [JointSpectrum.cut,JointSpectrum.cut,
    ← S.sub (energySymbol_bounded _) (energySymbol_bounded _)]
  apply congrArg S.read
  funext u
  have h₁ : (↑(j+1:ℕ):ℝ) < u.1 / T ↔ ¬ u.1 ≤ (1+(j:ℝ))*T := by
    rw [lt_div_iff₀ ht,not_le,Nat.cast_add,Nat.cast_one,add_comm (j:ℝ)]
  have h₂ : u.1 / T ≤ (↑(j+1:ℕ):ℝ)+1 ↔ u.1 ≤ (1+((j+1:ℕ):ℝ))*T := by
    rw [div_le_iff₀ ht,add_comm _ (1:ℝ)]
  simp only [heatSlice,sliceSymbol,energySymbol,h₁,h₂,Nat.succ_ne_zero,false_or]
  by_cases h : u.1 ≤ (1+(j:ℝ))*T
  · have h' : u.1 ≤ (1+((j+1:ℕ):ℝ))*T :=
      h.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le)
    simp only [h,h',if_true,sub_self,not_true_eq_false,false_and,if_false]
  simp [h]

omit [CompleteSpace H] in
theorem heat_exhaust (ht : 0 < T) {X Y : H →L[ℂ] H}
    (h : ∀ j, S.read (heatSlice T j) * X = S.read (heatSlice T j) * Y) : X = Y := by
  have b (j : ℕ) : S.cut ((1+(j:ℝ))*T) * X = S.cut ((1+(j:ℝ))*T) * Y := by
    induction j with
    | zero => simpa only [Nat.cast_zero,add_zero,one_mul,heatSlice_zero ht,JointSpectrum.cut] using h 0
    | succ j ih =>
      have k := h (j+1)
      rw [heat_step S ht,sub_mul,sub_mul,ih] at k
      exact sub_left_injective k
  apply heat_unique S
  intro d _
  obtain ⟨j,hj⟩ := exists_nat_gt (d/T)
  have hd : d ≤ (1+(j:ℝ))*T := (div_le_iff₀ ht).mp (by linarith)
  have e := congrArg (fun W : H →L[ℂ] H => S.cut d * W * S.cut d) (b j)
  simpa only [← mul_assoc,S.nested hd] using e

omit [CompleteSpace H] in
theorem heat_slice_high (S : JointSpectrum H) (ht : 0 < T) (j : ℕ) :
    S.read (heatSlice T j) * S.cut ((1+(j:ℝ))*T) = S.read (heatSlice T j) := by
  rw [JointSpectrum.cut,← S.mul (heatSlice_bdd _ _) (energySymbol_bounded _)]
  apply congrArg S.read
  funext u
  unfold heatSlice sliceSymbol
  split
  next h =>
    have k : u.1 ≤ (1+(j:ℝ))*T := (div_le_iff₀ ht).mp (by rw [add_comm]; exact h.2)
    simp [energySymbol,k]
  exact zero_mul _

omit [CompleteSpace H] in
theorem heat_orthogonal (S : JointSpectrum H) (T : ℝ) (j k : ℕ) :
    S.read (heatSlice T j) * S.read (heatSlice T k) =
      if j = k then S.read (heatSlice T k) else 0 := by
  rw [← S.mul (heatSlice_bdd _ _) (heatSlice_bdd _ _)]
  split
  next e =>
    subst k
    apply congrArg S.read
    funext u
    unfold heatSlice sliceSymbol
    split <;> simp
  next e =>
    refine Eq.trans (congrArg S.read ?_) S.zero
    funext u
    rcases lt_or_gt_of_ne e with h | h
    · exact slice_disjoint h _
    rw [mul_comm]
    exact slice_disjoint h _

#print axioms XuGap.EnergyUnits.heat_step
#print axioms XuGap.EnergyUnits.heat_exhaust
#print axioms XuGap.EnergyUnits.heat_slice_high
#print axioms XuGap.EnergyUnits.heat_orthogonal

end EnergyUnits
end XuGap
