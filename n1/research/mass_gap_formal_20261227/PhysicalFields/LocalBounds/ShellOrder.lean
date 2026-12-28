import LocalBounds.ShellTail
import LocalBounds.ShellInitial

/-!
# Radius-independent polynomial order for equal-time limits

Take one common full-word estimate on the disjoint union of all
windows and use the local commutation law only for the tail at each
fixed window. The prefactor is allowed to grow as the window shrinks.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5500
variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : EnergyPieces D H} [CompleteSpace H] {ι : Type*} {m : ℕ} {C : ℝ}

theorem Compose.window_order (E : EnergyPieces D H) (m : ℕ) (hc : 0 ≤ C)
    (l : List ι) (hl : l.Nodup) :
    ∃ d : ℕ, ∀ b : ContDiffBump (0:ℝ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SeparatedFields ι E m C b) n (a : EnergyInput E n) (U : H →L[ℂ] H),
      T.AtTimeZero l a U → ‖U‖ ≤ K*(1+(n:ℝ))^d := by
  let J := Σ b : ContDiffBump (0:ℝ), SeparatedFields ι E m C b
  have h₀ := varying_cost (E:=fun _ : J => E) (b:=fun i => i.1)
    (fun i => i.2) hc timeLow l
  obtain ⟨d,L,hL,init⟩ := h₀.initial_bound
  refine ⟨d,?_⟩
  intro b
  let G := SeparatedFields ι E m C b
  have h₁ := varying_cost (E:=fun _ : G => E) (b:=fun _ => b)
    (fun i => i) hc timeLow l
  have h₂ := decay_shell (E:=fun _ : G => E) (fun i => i) hc l hl
  obtain ⟨M,hM,tail⟩ := first_to_zero h₁ h₂
  refine ⟨L+M,add_nonneg hL hM,?_⟩
  intro T n a U hU
  rw [add_mul]
  refine (tail T n a U hU).trans (add_le_add ?_ ?_)
  · exact init ⟨b,T⟩ n a
  · exact le_mul_of_one_le_right hM (one_le_pow₀ (by simp))

theorem Compose.common_order (E : EnergyPieces D H) (m : ℕ) (hc : 0 ≤ C)
    (l : List ι) (hl : l.Nodup) :
    ∃ d : ℕ, ∀ b : ContDiffBump (0:ℝ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SeparatedFields ι E m C b) (e : ℝ), 0 ≤ e →
      ∀ (a : EnergyInput E (⌊e⌋₊+1)) (U : H →L[ℂ] H), T.AtTimeZero l a U →
      ∀ R : H →L[ℂ] H, ‖R‖ ≤ 1 → ‖R * U‖ ≤ K*(1+e)^d := by
  obtain ⟨d,h⟩ := window_order E m hc l hl
  refine ⟨d,fun b => ?_⟩
  obtain ⟨K,hK,cost⟩ := h b
  refine ⟨K*2^d,by positivity,?_⟩
  intro T e he a U hU R hR
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans
    ((cost T _ a U hU).trans ?_))
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hK
  push_cast
  linarith [Nat.floor_le he]

#print axioms XuGap.Compose.window_order
#print axioms XuGap.Compose.common_order
end XuGap
