import XuGap.ConeSum

/-!
# Summing the actual compressed translates on the energy band
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} (T : ShellTranslations P Ω)
    (A : ℝ → H →L[ℂ] H) {C E : ℝ}

def ShellTranslations.innerCut (E : ℝ) (n : ℕ) :=
  T.read centerTest.test A E (shrinkingTransfer 1 n)

def OuterBands : Prop :=
  T.Carries (fun E x => T.shift E x (A E)) ∧
  ∀ E, 0 < E → E ≤ 1/8 → T.shift E 0 (A E) = A E

variable {T A}

theorem OuterBands.start (u : OuterBands T A) (he : 0 < E) (hu : E ≤ 1/8) :
    T.innerCut A E 0 = A E := by
  obtain ⟨_,U,_⟩ := u.1 E he hu
  change shellRead centerTest.test (shrinkingTransfer 1 0 * E)
    (fun x => T.shift E x (A E)) = A E
  rw [show shrinkingTransfer 1 0 * E = E by simp [shrinkingTransfer],U.plateau he]
  exact u.2 E he hu

theorem OuterBands.step (u : OuterBands T A) (he : 0 < E) (hu : E ≤ 1/8) (n : ℕ) :
    T.innerCut A E n - T.innerCut A E (n+1) =
      T.read centerRing.test A E (shrinkingTransfer 1 n) := by
  obtain ⟨_,U,_⟩ := u.1 E he hu
  change shellRead centerTest.test (shrinkingTransfer 1 n * E) (fun x => T.shift E x (A E)) -
    shellRead centerTest.test (shrinkingTransfer 1 (n+1) * E) (fun x => T.shift E x (A E)) = _
  rw [shrinkingTransfer_succ,div_mul_eq_mul_div,U.step]
  rfl

theorem shrinkingTransfer_le (n : ℕ) : shrinkingTransfer 1 n ≤ 1 := by
  rw [shrinkingTransfer,one_mul]
  exact pow_le_one₀ (by norm_num) (by norm_num)

variable (u : OuterBands T A)
    (h : ∀ E, 0 < E → E ≤ 1/8 → Tendsto (T.innerCut A E) atTop (𝓝 0))
    (b : ∀ E, 0 < E → E ≤ 1/8 → ∀ s, 0 < s → s ≤ 1 →
      ‖T.read centerRing.test A E s‖ ≤ C * E^5 * s^((3:ℝ)/2))
    (hc : 0 ≤ C)

include u h b hc in
theorem OuterBands.tail (he : 0 < E) (hu : E ≤ 1/8) (n : ℕ) :
    ‖T.innerCut A E n‖ ≤ (8/7)*(C*E^5)*(1/2:ℝ)^(3*n) := by
  refine low_shell_sum _ (by positivity) (fun m => ?_) (h E he hu) n
  rw [u.step he hu,← shell_power_exact]
  exact b E he hu _ (shrinkingTransfer_pos zero_lt_one m) (shrinkingTransfer_le m)

include u h b hc in
theorem OuterBands.bound (he : 0 < E) (hu : E ≤ 1/8) : ‖A E‖ ≤ (8/7*C)*E^5 := by
  simpa only [u.start he hu,Nat.mul_zero,pow_zero,mul_one,mul_assoc] using
    u.tail h b hc he hu 0

include u h b hc in
theorem OuterBands.strict (hp : ∀ E, 0 < E → ‖P E‖ ≤ 1)
    (v : ∀ s, 0 < s → s ≤ 1 →
      Tendsto (fun E => ‖P E (T.read centerRing.test A E s Ω)‖ / E^5) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E => ‖P E (A E Ω)‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
  let f := fun E n => P E (T.innerCut A E n Ω)
  have g : Tendsto (fun E => ‖f E 0‖ / E^5) (𝓝[>] 0) (𝓝 0) := by
    refine telescope_strict (K := 8/7*C*‖Ω‖) ?_ ?_
    · intro E he hu n
      refine (vacuumRead_bound _ (hp E he) Ω).trans
        ((mul_le_mul_of_nonneg_right (u.tail h b hc he hu n) (norm_nonneg Ω)).trans_eq ?_)
      ring
    intro m
    refine (v _ (shrinkingTransfer_pos zero_lt_one m) (shrinkingTransfer_le m)).congr' ?_
    filter_upwards [low_energy] with E he
    simp only [f,← map_sub,← ContinuousLinearMap.sub_apply,u.step he.1 he.2]
  refine g.congr' ?_
  filter_upwards [low_energy] with E he
  simp only [f,u.start he.1 he.2]

#print axioms XuGap.OuterBands.start
#print axioms XuGap.OuterBands.step
#print axioms XuGap.shrinkingTransfer_le
#print axioms XuGap.OuterBands.tail
#print axioms XuGap.OuterBands.bound
#print axioms XuGap.OuterBands.strict

end XuGap
