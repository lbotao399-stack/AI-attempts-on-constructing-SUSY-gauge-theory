import TargetThinQuotient.Characterization

/-! A finite spanning list, with repetitions allowed, gives controlled coefficients in the sum norm. No prior bound on a matrix inverse is assumed. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
def cost (v : I → B) (K : ℝ) : Prop :=
  ∀ u : B, ∃ y : I → ℂ, (∑ i, y i • v i) = u ∧ (∑ i, ‖y i‖) ≤ K * ‖u‖

def synthesize (v : I → B) : (I → ℂ) →ₗ[ℂ] B where
  toFun y := ∑ i, y i • v i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.smul_sum,mul_smul]

theorem coefficients [FiniteDimensional ℂ B]
    (span : Submodule.span ℂ (Set.range v) = ⊤) : ∃ K > 0, cost v K := by
  letI := FiniteDimensional.complete ℂ B
  let T := LinearMap.toContinuousLinearMap (synthesize v)
  have e : Function.Surjective T := by
    intro u
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v) (x := u)).mp
    rw [span]
    exact Submodule.mem_top
  obtain ⟨C,p,g⟩ := T.exists_preimage_norm_le e
  refine ⟨(Fintype.card I : ℝ) * C + 1,by positivity,?_⟩
  intro u
  obtain ⟨y,a,b⟩ := g u
  refine ⟨y,a,?_⟩
  calc
    _ ≤ ∑ _i : I, C * ‖u‖ := Finset.sum_le_sum fun i _ => (norm_le_pi_norm y i).trans b
    _ = ((Fintype.card I : ℝ) * C) * ‖u‖ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.cost
#print axioms TargetThinQuotient.synthesize
#print axioms TargetThinQuotient.coefficients
