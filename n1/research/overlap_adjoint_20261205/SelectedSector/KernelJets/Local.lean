import KernelJets.Exponent

/-! Rates can be enlarged without changing the price of the unmarked product. Bounded profiles need only their actual derivatives on a common neighbourhood. -/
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

variable {W : chart → ℝ} {F : chart → E → ℂ}

theorem Variation.increase (p : Variation K u D W F) (le : D ≤ B) : Variation K u B W F := by
  refine ⟨p.rate.trans le,p.pos,p.measured,fun z => ?_,p.near⟩
  exact (p.atCenter z).enlarge (mul_nonneg p.rate (energy_pos _).le)
    (mul_le_mul_of_nonneg_right le (energy_pos _).le) (p.pos z) le_rfl

theorem localVariation (hd : 0 ≤ D) (hw : ∀ z, 0 ≤ W z)
    (mf : ∀ w, Measurable (fun z => F z w))
    (bd : ∀ᶠ w in 𝓝 u, ∀ z, priced K w (D*energy z.val) (W z) (F z)) :
    Variation K u D W F := by
  refine ⟨hd,hw,mf,bd.self_of_nhds,fun δ hδ => ⟨D,1,hd,zero_le_one,?_⟩⟩
  filter_upwards [bd] with w h z
  rw [one_mul]
  have e := energy_pos z.val
  exact (h z).enlarge (by positivity) le_rfl (hw z)
    (le_mul_of_one_le_right (hw z) (Real.one_le_exp (by positivity)))

theorem unitVariation (hd : 0 ≤ D) (mf : ∀ w, Measurable (fun z => F z w))
    (bd : ∀ᶠ w in 𝓝 u, ∀ z, priced K w D 1 (F z)) :
    Variation K u D (fun _ => 1) F := by
  apply localVariation hd (fun _ => zero_le_one) mf
  filter_upwards [bd] with w h z
  exact (h z).enlarge hd (le_mul_of_one_le_right hd (energy_one _)) zero_le_one le_rfl

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Variation.increase
#print axioms XuGap.KernelJets.localVariation
#print axioms XuGap.KernelJets.unitVariation
