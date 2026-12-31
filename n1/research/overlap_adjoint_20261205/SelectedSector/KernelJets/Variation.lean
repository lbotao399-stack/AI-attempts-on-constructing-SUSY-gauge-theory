import KernelJets.Uniform

/-! A scalar multiplier can vanish. Its centre cost and its local domination cost are separate. Only the centre cost is used in the final price. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}

structure Variation (K : ℕ) (u : E) (D : ℝ) (P : chart → ℝ) (f : chart → E → ℂ) : Prop where
  rate : 0 ≤ D
  pos : ∀ z, 0 ≤ P z
  measured : ∀ w, Measurable (fun z => f z w)
  atCenter : ∀ z, priced K u (D*energy z.val) (P z) (f z)
  near : ∀ δ : ℝ, 0 < δ → ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
    ∀ᶠ w in 𝓝 u, ∀ z, priced K w (A*energy z.val)
      (L*P z*Real.exp (δ*energy z.val)) (f z)

variable {P T : chart → ℝ} {f h : chart → E → ℂ}
    (p : Variation K u D P f) (q : Variation K u B T h)

include p q in
theorem Variation.mul :
    Variation K u (D+B) (fun z => P z*T z) (fun z w => f z w*h z w) := by
  refine ⟨add_nonneg p.rate q.rate,fun z => mul_nonneg (p.pos z) (q.pos z),
    fun w => (p.measured w).mul (q.measured w),fun z => ?_,fun δ hd => ?_⟩
  · rw [add_mul]
    exact (p.atCenter z).mul (q.atCenter z)
  obtain ⟨A,L,ha,hl,hf⟩ := p.near (δ/2) (by positivity)
  obtain ⟨A',L',ha',hl',hh⟩ := q.near (δ/2) (by positivity)
  refine ⟨A+A',L*L',by positivity,by positivity,?_⟩
  filter_upwards [hf,hh] with w pf ph z
  rw [add_mul]
  have e := (pf z).mul (ph z)
  have d := Real.exp_add (δ/2*energy z.val) (δ/2*energy z.val)
  rw [show δ/2*energy z.val+δ/2*energy z.val = δ*energy z.val by ring] at d
  rw [d]
  convert! e using 1
  ring

theorem fixed (c : chart → ℂ) (mc : Measurable c) (hc : ∀ z, ‖c z‖ ≤ P z) :
    Variation K u 0 P (fun z _ => c z) := by
  have nn : ∀ z, 0 ≤ P z := fun z => (norm_nonneg _).trans (hc z)
  have val (w : E) (z : chart) : priced K w (0*energy z.val) (P z) (fun _ => c z) := by
    rw [zero_mul]
    exact (WickJets.constant K w (c z)).enlarge le_rfl le_rfl (norm_nonneg _) (hc z)
  refine ⟨le_rfl,nn,fun _ => mc,val u,fun δ hδ => ⟨0,1,le_rfl,zero_le_one,?_⟩⟩
  exact Eventually.of_forall fun w z => (val w z).enlarge (by simp) le_rfl (nn z)
    (by rw [one_mul]; exact le_mul_of_one_le_right (nn z) (Real.one_le_exp (mul_nonneg hδ.le (energy_pos _).le)))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Variation
#print axioms XuGap.KernelJets.Variation.mul
#print axioms XuGap.KernelJets.fixed
