import ToVBound

/-! A scalar integral identity tested on a total family extends to all bras. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace OSInsertion
variable {X W H : Type} [MeasureSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Integral (Y : X → H) (b v : H) : Prop :=
  Integrable (fun x => ⟪v,Y x⟫_ℂ) ∧ ⟪v,b⟫_ℂ = ∫ x, ⟪v,Y x⟫_ℂ

theorem on_span {Y : X → H} {b : H} (A : W → H) (a : ∀ w, Integral Y b (A w))
    {v : H} (hv : v ∈ Submodule.span ℂ (range A)) : Integral Y b v := by
  unfold Integral at *
  induction hv using Submodule.span_induction with
  | mem v h => obtain ⟨w,rfl⟩ := h; exact a w
  | zero => simp
  | add u v _ _ i j =>
    simp only [inner_add_left, integral_add i.1 j.1, i.2, j.2]
    exact ⟨i.1.add j.1,trivial⟩
  | smul c u _ i =>
    simp only [inner_smul_left, integral_const_mul, i.2]
    exact ⟨i.1.const_mul (conj c),trivial⟩

theorem dominated {Y : X → H} {b : H} {G : X → ℝ} (ig : Integrable G)
    (bound : ∀ᵐ x, ‖Y x‖ ≤ G x) (A : W → H) (d : Dense (Submodule.span ℂ (range A) : Set H))
    (a : ∀ w, Integral Y b (A w)) (v : H) : ⟪v,b⟫_ℂ = ∫ x, ⟪v,Y x⟫_ℂ := by
  obtain ⟨f,hf,t⟩ := mem_closure_iff_seq_limit.mp (d v)
  have r := fun j => on_span A a (hf j)
  obtain ⟨C,c⟩ := t.norm.bddAbove_range
  have lim : Tendsto (fun j => ∫ x, ⟪f j,Y x⟫_ℂ) atTop (𝓝 (∫ x, ⟪v,Y x⟫_ℂ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * G x)
      (fun j => (r j).1.aestronglyMeasurable) (ig.const_mul C)
    · intro j
      filter_upwards [bound] with x hx
      have m := c (Set.mem_range_self j)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul m hx (norm_nonneg _)
        ((norm_nonneg _).trans m))
    · exact Eventually.of_forall fun x => t.inner tendsto_const_nhds
  simp only [← fun j => (r j).2] at lim
  exact tendsto_nhds_unique (t.inner tendsto_const_nhds) lim

theorem scalar_limit {Y : X → H} {Yj : ℕ → X → H} {b v : H} {G : X → ℝ}
    (ig : Integrable G) (bound : ∀ᵐ x, ∀ j, ‖Yj j x‖ ≤ G x)
    (lim : ∀ᵐ x, Tendsto (fun j => Yj j x) atTop (𝓝 (Y x)))
    (m : ∀ j, AEStronglyMeasurable (fun x => ⟪v,Yj j x⟫_ℂ) volume)
    (z : Tendsto (fun j => ∫ x, ⟪v,Yj j x⟫_ℂ) atTop (𝓝 ⟪v,b⟫_ℂ)) :
    Integral Y b v := by
  have k : ∀ j, ∀ᵐ x, ‖⟪v,Yj j x⟫_ℂ‖ ≤ ‖v‖ * G x := by
    intro j
    filter_upwards [bound] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _))
  have p : ∀ᵐ x, Tendsto (fun j => ⟪v,Yj j x⟫_ℂ) atTop (𝓝 ⟪v,Y x⟫_ℂ) :=
    lim.mono fun _ h => tendsto_const_nhds.inner h
  have i := ig.const_mul ‖v‖
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae _ m p,?_⟩,?_⟩
  · exact hasFiniteIntegral_of_dominated_convergence i.hasFiniteIntegral k p
  exact tendsto_nhds_unique z (tendsto_integral_of_dominated_convergence _ m i k p)

#print axioms OSInsertion.Integral
#print axioms OSInsertion.on_span
#print axioms OSInsertion.dominated
#print axioms OSInsertion.scalar_limit
end OSInsertion
