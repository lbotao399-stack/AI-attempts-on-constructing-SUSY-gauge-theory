import WindowJets.Exterior

/-! Insert the actual columns in the residual and combine the two derivative rates. A nonnegative shift retains one denominator in the defect. -/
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

theorem marked.increase (p : marked K u t D P f) (hd : 0 ≤ D) (h : t ≤ Q) :
    marked K u Q D P f :=
  ⟨p.plain,fun i a b => (p.active i a b).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h p.nn) (pow_nonneg hd i))⟩

omit [DecidableEq G] in
theorem product {V : E → Matrix G G ℝ}
    (p : ∀ i j, marked K u t D (A i j) (fun w => U w i j))
    (q : ∀ i j, marked K u t B (R i j) (fun w => V w i j)) (i j : G) :
    marked K u t (D+B) ((A*R) i j) (fun w => (U w * V w) i j) :=
  total _ _ (fun l => (p i l).mul (q l j))

include h in
theorem Family.inverse_nn (i j : G) : 0 ≤ inversePrice K d ρ m M P L i j :=
  env_nn (kernel_nn h.spec) (fun a b => add_nonneg (h.price.nn a b)
    (diag_nn (h.spec.gap.trans h.spec.high) a b)) K i j

include h hv in
theorem Family.defect (i j : G) :
    marked K u t (D+K*D)
      (factor M v * outside O (L * inversePrice K d ρ m M P L) j i)
      (fun w => actualDefect (U w) O v j i) := by
  have hM := h.spec.gap.trans h.spec.high
  have kd := mul_nonneg (Nat.cast_nonneg K) h.hd
  by_cases e : j ∈ O.patch i
  · simp only [actualWindowDefectInside _ (h.positive _) O v hv i j e,outside,if_pos e,mul_zero]
    exact fixed 0 (le_of_eq (norm_zero)) h.ht (add_nonneg h.hd kd)
  simp only [exterior O i j e,outside,if_neg e]
  have c (l k) := (h.column O hv k l).increase kd
    (mul_le_of_le_one_left h.ht (factor_le hM hv))
  have p := product (V := fun w => actualRtilde (U w) O v)
    (R := factor M v • inversePrice K d ρ m M P L) h.jets c j i
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul] at p
  exact p

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.marked.increase
#print axioms XuGap.WindowJets.product
#print axioms XuGap.WindowJets.Family.inverse_nn
#print axioms XuGap.WindowJets.Family.defect
