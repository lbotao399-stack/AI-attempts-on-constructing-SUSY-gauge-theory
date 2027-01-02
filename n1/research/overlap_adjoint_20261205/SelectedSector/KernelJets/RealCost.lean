import KernelJets.Budget

/-! Real row estimates use the actual signs and factors of one half. Combining rows with different displacements may enlarge the common derivative rate. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {f h : E → ℝ} {P Q : ℝ}

theorem sum_two (a : priced K u D P f) (b : priced K u D Q h) :
    priced K u D (P+Q) (fun w => f w+h w) := by
  refine ⟨a.1.add b.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (f+h) u‖ ≤ _
  rw [iteratedFDeriv_add_apply (a.1.of_le hn).contDiffAt (b.1.of_le hn).contDiffAt,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (a.2 k hk) (b.2 k hk))

theorem minus (a : priced K u D P f) (b : priced K u D Q h) :
    priced K u D (P+Q) (fun w => f w-h w) := by
  refine ⟨a.1.sub b.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (f-h) u‖ ≤ _
  rw [iteratedFDeriv_sub_apply (a.1.of_le hn).contDiffAt (b.1.of_le hn).contDiffAt,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (a.2 k hk) (b.2 k hk))

theorem by_const {a : ℝ} (ha : ‖a‖ ≤ B) (p : priced K u D P f) :
    priced K u D (B*P) (fun w => a*f w) := by
  simpa only [zero_add] using multiply
    (relax (constant K u a) le_rfl le_rfl (norm_nonneg _) ha) p

theorem half (p : priced K u D P f) :
    priced K u D (P/2) (fun w => f w / 2) := by
  simpa only [inv_mul_eq_div] using
    by_const (a := (2:ℝ)⁻¹) (B := 2⁻¹) (by norm_num) p

theorem square (p : priced K u D P f) :
    priced K u (D+D) (P^2) (fun w => (f w)^2) := by
  simpa only [sq] using multiply p p

theorem upgrade (h : priced K u D P f) (hd : 0 ≤ D) (hb : D ≤ B) :
    priced K u B P f :=
  relax h hd hb ((norm_nonneg (f u)).trans (by simpa using h.2 0 (Nat.zero_le _))) le_rfl

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.sum_two
#print axioms XuGap.KernelJets.minus
#print axioms XuGap.KernelJets.by_const
#print axioms XuGap.KernelJets.half
#print axioms XuGap.KernelJets.square
#print axioms XuGap.KernelJets.upgrade
