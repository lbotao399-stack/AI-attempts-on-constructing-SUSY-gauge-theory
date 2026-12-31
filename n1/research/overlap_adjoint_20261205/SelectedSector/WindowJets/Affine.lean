import WindowJets.Center

/-! The inverse starts with the undifferentiated entry. Its remainder retains the small factor at every nonzero order. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

theorem affine (a : ℝ) (ha : ‖a‖ ≤ P) (p : priced K u D (t*Q) f)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (hq : 0 ≤ Q) :
    marked K u t D (P+Q) (fun w => a+f w) := by
  have a₀ := fixed (K := K) (u := u) a ha ht hd
  refine ⟨KernelJets.sum_two a₀.plain
    (KernelJets.relax p hd le_rfl (mul_nonneg ht hq) (mul_le_of_le_one_left hq lt)),fun i lo hi => ?_⟩
  have hn : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [show (fun w => a+f w) = (fun _ => a) + f from rfl,
    iteratedFDeriv_add contDiff_const (p.1.of_le hn),Pi.add_apply,
    iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,zero_add]
  exact (p.2 _ hi).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a₀.nn) ht) (pow_nonneg hd _))

theorem scalar (a : ℝ) (ha : ‖a‖ ≤ P) (p : priced K u D (t*Q) f) :
    priced K u D (t*(P*Q)) (fun w => a * f w) := by
  have h := KernelJets.multiply (KernelJets.relax (constant K u a) le_rfl le_rfl
    (norm_nonneg _) ha) p
  rw [zero_add,← mul_left_comm] at h
  exact h

theorem marked.mono (p : marked (K+1) u t D P f) :
    marked K u t D P f := by simpa only [Nat.add_sub_cancel] using p.lower

theorem base (hf : ContDiff ℝ 0 f) (h : ‖f u‖ ≤ P) : marked 0 u t D P f := by
  refine ⟨⟨hf,fun i hi => ?_⟩,fun i lo hi => by omega⟩
  obtain rfl : i = 0 := by omega
  simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using h

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.affine
#print axioms XuGap.WindowJets.scalar
#print axioms XuGap.WindowJets.marked.mono
#print axioms XuGap.WindowJets.base
