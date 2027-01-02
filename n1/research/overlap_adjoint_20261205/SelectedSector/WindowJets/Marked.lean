import KernelJets.RealCost

/-! For a varying linear coefficient the small factor is charged once, at every strictly positive order. An affine offset can instead be small at all orders. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

structure marked (K : ℕ) (u : E) (t D P : ℝ) (f : E → ℝ) : Prop where
  plain : priced K u D P f
  active : ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f u‖ ≤ D^i * (t*P)

theorem cost (p : priced K u D P f) : ‖f u‖ ≤ P := by
  simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using p.2 0 (Nat.zero_le _)

theorem marked.nn (p : marked K u t D P f) : 0 ≤ P :=
  (norm_nonneg _).trans (cost p.plain)

theorem fixed (a : ℝ) (ha : ‖a‖ ≤ P) (ht : 0 ≤ t) (hd : 0 ≤ D) :
    marked K u t D P (fun _ => a) := by
  have hp := (norm_nonneg _).trans ha
  refine ⟨KernelJets.relax (constant K u a) le_rfl hd (norm_nonneg _) ha,fun i lo _ => ?_⟩
  rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,norm_zero]
  positivity

theorem marked.expand (p : marked K u t D P f) (ht : 0 ≤ t) (hd : 0 ≤ D)
    (le : D ≤ B) (bound : P ≤ Q) : marked K u t B Q f := by
  refine ⟨KernelJets.relax p.plain hd le p.nn bound,fun i lo hi => (p.active _ lo hi).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ hd le _) (mul_le_mul_of_nonneg_left bound ht)
    (mul_nonneg ht p.nn) (pow_nonneg (hd.trans le) _)

theorem marked.lower (p : marked K u t D P f) :
    marked (K-1) u t D P f := by
  refine ⟨⟨p.plain.1.of_le (by exact_mod_cast (show K-1 ≤ K by omega)),?_⟩,?_⟩
  · exact fun _ hi => p.plain.2 _ (by omega)
  exact fun _ i j => p.active _ i (by omega)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.marked
#print axioms XuGap.WindowJets.cost
#print axioms XuGap.WindowJets.marked.nn
#print axioms XuGap.WindowJets.fixed
#print axioms XuGap.WindowJets.marked.expand
#print axioms XuGap.WindowJets.marked.lower
