import WindowJets.Locality

/-! Use the full inverse to bound the error of the numerical columns. The full inverse never enters the definition of a local coefficient. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

variable (h : Family K u t D d ρ m M P U L)

variable (O : NativeWindowRoster G) {v : ℝ} (hv : 0 ≤ v)

variable {r : ℝ}


include h in
theorem Family.whole (i j : G) :
    marked K u t (K*D) (inversePrice K d ρ m M P L i j)
      (fun w => (U w)⁻¹ i j) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.spec.gap.trans h.spec.high).ne']
  simpa only [e,one_mul,shifted,actualWindow,Function.Embedding.refl_apply,
    zero_smul,add_zero,Function.Embedding.coe_refl,Matrix.submatrix_id_id]
    using h.principal (Function.Embedding.refl G) (le_refl 0) i j

include h in
theorem Family.zero (i j : G) :
    marked K u t (D+K*D) (outside O (L * inversePrice K d ρ m M P L) i j)
      (fun w => actualDefect (U w) O 0 i j) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.spec.gap.trans h.spec.high).ne']
  simpa only [e,one_mul] using h.defect O (le_refl 0) j i

include h in
theorem Family.comparison (i j : G) :
    marked K u t (K*D+(D+K*D))
      ((inversePrice K d ρ m M P L * outside O (L*inversePrice K d ρ m M P L)) i j)
      (fun w => (actualRtilde (U w) O 0-(U w)⁻¹) i j) := by
  simp only [← actualWindowErrorIdentity _ (h.positive _) O]
  exact product (U := fun w => (U w)⁻¹) (V := fun w => actualDefect (U w) O 0)
    h.whole (h.zero O) i j

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Family.whole
#print axioms XuGap.WindowJets.Family.zero
#print axioms XuGap.WindowJets.Family.comparison
