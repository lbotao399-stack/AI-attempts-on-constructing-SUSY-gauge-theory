import ToVBound

/-! Uniformly norm-bounded kets are weakly determined by a total set of bras. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace OSInsertion
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem weak_span (A : W → H) {u : ℕ → H}
    (a : ∀ w, Tendsto (fun j => ⟪A w,u j⟫_ℂ) atTop (𝓝 0))
    {v : H} (hv : v ∈ Submodule.span ℂ (range A)) :
    Tendsto (fun j => ⟪v,u j⟫_ℂ) atTop (𝓝 0) := by
  induction hv using Submodule.span_induction with
  | mem v h => obtain ⟨w,rfl⟩ := h; exact a w
  | zero => simp
  | add x y _ _ i j => simpa only [inner_add_left,add_zero] using i.add j
  | smul c x _ i => simpa only [inner_smul_left,mul_zero] using i.const_mul (conj c)

theorem weak_dense (A : W → H) (d : Dense (Submodule.span ℂ (range A) : Set H))
    {u : ℕ → H} (b : ∃ C : ℝ, ∀ j, ‖u j‖ ≤ C)
    (a : ∀ w, Tendsto (fun j => ⟪A w,u j⟫_ℂ) atTop (𝓝 0)) (y : H) :
    Tendsto (fun j => ⟪y,u j⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := b
  let D := |C|+1
  have p : 0 < D := by unfold D; positivity
  have c : C ≤ D := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨v,hv,k⟩ := Metric.mem_closure_iff.mp (d y) ((ε/2)/D) (div_pos (half_pos e) p)
  rw [dist_eq_norm] at k
  filter_upwards [Metric.tendsto_nhds.mp (weak_span A a hv) (ε/2) (half_pos e)] with j hj
  rw [dist_zero_right] at hj ⊢
  have l : ‖⟪y-v,u j⟫_ℂ‖ < ε/2 :=
    (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ((b j).trans c) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀ p).mp k))
  have eq : ⟪y,u j⟫_ℂ = ⟪y-v,u j⟫_ℂ + ⟪v,u j⟫_ℂ := by rw [inner_sub_left,sub_add_cancel]
  rw [eq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add l hj).trans_eq (add_halves ε))

#print axioms OSInsertion.weak_span
#print axioms OSInsertion.weak_dense
end OSInsertion
