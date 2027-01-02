import WickJets.Scalar

/-! A sharper value estimate is used on unmarked factors. One marked derivative pays the change of envelope. Zero envelopes need no division. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {a : E} {d D B P : ℝ} {f g : E → ℂ}

theorem priced.sub (hf : priced K a d B f) (hg : priced K a d P g) :
    priced K a d (B+P) (fun w => f w - g w) := by
  refine ⟨hf.1.sub hg.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (f-g) a‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.1.of_le hn).contDiffAt (hg.1.of_le hn).contDiffAt,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

theorem priced.shrink (hf : priced K a d B f) (val : ‖f a‖ ≤ P)
    (hd : 0 ≤ d) (le : d ≤ D) (paid : d*B ≤ D*P) : priced K a D P f := by
  refine ⟨hf.1,fun k hk => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using val
  | succ k =>
    refine (hf.2 (k+1) hk).trans ?_
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ hd le _) paid
      (mul_nonneg hd ((norm_nonneg _).trans hf.value)) (pow_nonneg (hd.trans le) _)

theorem priced.vanish (K : ℕ) (a : E) (D : ℝ) (zero : ∀ w, ‖f w‖ ≤ 0) :
    priced K a D 0 f := by
  have eq : f = fun _ => 0 := funext fun w => norm_le_zero_iff.mp (zero w)
  rw [eq]
  refine ⟨contDiff_const,fun k _ => ?_⟩
  simp

end
end XuGap.WickJets
#print axioms XuGap.WickJets.priced.sub
#print axioms XuGap.WickJets.priced.shrink
#print axioms XuGap.WickJets.priced.vanish
