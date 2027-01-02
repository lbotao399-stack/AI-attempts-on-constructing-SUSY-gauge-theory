import KernelJets.Motion

/-! The actual normalized change in the held law has centre price one. Differentiability and local domination follow from the input jets. -/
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
variable [DecidableEq ι] {J : Type} [Fintype J]
    {A : E → Matrix ι ι ℝ} {β : ℂ} {Z : chart → E → ι → ℝ}
    {j : chart → J → E → ℝ} {g R L c H C : ℝ} {dim : ℕ}
variable (m : Motion K u A β Z j g D B R L c H C) (dim : ℕ)

include m in
theorem Motion.relative :
    ∀ᶠ w in 𝓝 u, ∀ z, priced K w
      ((jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R)*energy (Z z w)) 1
      (fun a => change A u β Z j g dim z a / change A u β Z j g dim z w) := by
  filter_upwards [m.matrix,m.move,m.chartBounds] with w h v p z
  simp only [change,div_div_div_cancel_right₀ (m.nz dim z u)]
  exact full A w m.pos m.hd m.hb h.1 h.2 (Z z) m.hr m.hl (m.smooth z) (v z) β m.realPart
    (j z) m.hc m.hH m.hC (m.positive z) (fun i => (p z i).1) (fun i => (p z i).2) m.scale dim

include m in
theorem Motion.variation (hk : 1 ≤ K) :
    Variation K u (jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R) (fun _ => 1)
      (change A u β Z j g dim) := by
  have one (z : chart) : change A u β Z j g dim z u = 1 := div_self (m.nz dim z u)
  have v (z : chart) := (m.relative dim).self_of_nhds z
  simp only [one,div_one,m.center] at v
  have hd : 0 ≤ jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R :=
    add_nonneg (jacRate_nn m.hc m.hH m.hC) (rate_nn m.hd m.hb m.hl)
  refine ⟨hd,fun _ => zero_le_one,m.measured dim,v,fun δ hδ => ?_⟩
  have sp : ∀ᶠ w in 𝓝 u, ∀ z, ‖iteratedFDeriv ℝ 1 (Z z) w‖ ≤ R*L := by
    filter_upwards [m.move] with w p z
    simpa only [pow_one] using p z 1 le_rfl hk
  have tr := transported Z m.smooth hk _ (fun z => (v z).1)
    (fun z w => div_ne_zero (m.nz dim z w) (m.nz dim z u))
    one hd hδ (mul_nonneg m.hr m.hl) sp (m.relative dim)
  refine ⟨(jacRate (Fintype.card J) K c H C + rate (Fintype.card ι) K β D B L R) * (2 + 2*(Fintype.card ι:ℝ)),1,?_,zero_le_one,?_⟩
  · exact mul_nonneg hd (by positivity)
  · simpa only [m.center,one_mul,mul_one] using tr

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Motion.relative
#print axioms XuGap.KernelJets.Motion.variation
