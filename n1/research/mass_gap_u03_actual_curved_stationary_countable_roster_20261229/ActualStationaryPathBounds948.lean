import XuGap.ActualStationaryPathForceJets948

/-! Uniform finite-path derivative estimates, in actual operator norm.
The factorial-weighted marked occurrence derivatives are already exact. -/
noncomputable section
namespace XuGap.ActualStationaryPathBounds948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947
open XuGap.ActualStationaryPathForceJets948
open NormedSpace

theorem jet_bounds (p : List Mat) (M : ℝ) (hM : 0≤M)
    (h : ∀ a∈p, ‖a‖≤M) :
    ‖first p 0‖≤(p.length:ℝ)*M ∧
    ‖second p 0‖≤(p.length:ℝ)^2*M^2 ∧
    ‖third p 0‖≤(p.length:ℝ)^3*M^3 := by
  induction p with
  | nil=>simp [first,second,third]
  | cons a p ih=>
    have ha : ‖a‖≤M := h a (by simp)
    obtain ⟨h1,h2,h3⟩ := ih (fun b hb=>h b (by simp [hb]))
    have hA2 : ‖a^2‖≤M^2 := (norm_pow_le a 2).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    have hA3 : ‖a^3‖≤M^3 := (norm_pow_le a 3).trans (pow_le_pow_left₀ (norm_nonneg _) ha 3)
    have b1 : ‖a*first p 0‖≤M*((p.length:ℝ)*M) :=
      (norm_mul_le _ _).trans (mul_le_mul ha h1 (norm_nonneg _) hM)
    have b2 : ‖a^2*first p 0‖≤M^2*((p.length:ℝ)*M) :=
      (norm_mul_le _ _).trans (mul_le_mul hA2 h1 (norm_nonneg _) (by positivity))
    have b3 : ‖a*second p 0‖≤M*((p.length:ℝ)^2*M^2) :=
      (norm_mul_le _ _).trans (mul_le_mul ha h2 (norm_nonneg _) hM)
    simp only [first,second,third,word_zero,zero_smul,exp_zero,one_mul,mul_one,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨?_,?_,?_⟩
    · exact (norm_add_le _ _).trans (by linarith)
    · calc
        _ ≤ ‖a^2‖+‖2 • (a*first p 0)‖+‖second p 0‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ _ := by
          have b : ‖2 • (a*first p 0)‖≤(2:ℕ)*‖a*first p 0‖ := norm_nsmul_le
          push_cast at b
          nlinarith
    · calc
        _ ≤ ‖a^3‖+‖3 • (a^2*first p 0)‖+‖3 • (a*second p 0)‖+‖third p 0‖ :=
          (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
            (add_le_add_right (norm_add_le _ _) _)) _)
        _ ≤ _ := by
          have b : ‖3 • (a^2*first p 0)‖≤(3:ℕ)*‖a^2*first p 0‖ := norm_nsmul_le
          have c : ‖3 • (a*second p 0)‖≤(3:ℕ)*‖a*second p 0‖ := norm_nsmul_le
          push_cast at b c
          nlinarith

end XuGap.ActualStationaryPathBounds948
end
#print axioms XuGap.ActualStationaryPathBounds948.jet_bounds
