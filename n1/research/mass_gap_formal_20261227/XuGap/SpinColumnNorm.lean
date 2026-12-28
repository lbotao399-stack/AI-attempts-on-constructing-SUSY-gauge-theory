import XuGap.ChartCharges

/-!
# The sharp bound for a supercharge in any normalized spinor direction

Use the trace before Cauchy-Schwarz. This keeps the constant 2 on
the full two-component linear combination of the charges.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


omit [CompleteSpace H] in
theorem combined_norm (u : WeylPair) (hu : ‖u 0‖^2 + ‖u 1‖^2 = 1) (v w : H) :
    ‖u 0 • v + u 1 • w‖^2 ≤ ‖v‖^2+‖w‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul,norm_smul]
  have h := sq_nonneg (‖u 0‖ * ‖w‖ - ‖u 1‖ * ‖v‖)
  nlinarith only [h,congrArg (fun x : ℝ => x*(‖v‖^2+‖w‖^2)) hu]

def ContinuumSector.spinBandQ (e : ℝ) (u : WeylPair) :=
  spinEval u fun i => X.fields.susy.bandQ X.energy i e

def ContinuumSector.spinBandBar (e : ℝ) (u : WeylPair) :=
  spinEval (conj u) fun i => X.fields.susy.bandBar X.energy i e

variable {e : ℝ} {u : WeylPair}

theorem ContinuumSector.spin_pair_norm (he : 0 ≤ e) (hu : spinRay u 0 = 1) (x : H) :
    ‖X.spinBandQ e u x‖^2 + ‖X.spinBandBar e u x‖^2 ≤ (2*Real.sqrt e*‖x‖)^2 := by
  have h : ‖u 0‖^2 + ‖u 1‖^2 = 1 := by
    simpa only [spinRay_time,Complex.normSq_eq_norm_sq] using hu
  have h' : ‖(conj u) 0‖^2 + ‖(conj u) 1‖^2 = 1 := by simpa using h
  simp only [spinBandQ,spinBandBar,spinEval,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he]
  refine (add_le_add (combined_norm u h _ _) (combined_norm (conj u) h' _ _)).trans ?_
  let a := X.energy.core he x
  have h₁ := (Complex.re_le_norm ⟪a,X.fields.susy.P 0 a⟫_ℂ).trans
    (norm_inner_le_norm a (X.fields.susy.P 0 a))
  have h₂ := (X.energy.low e he a (X.energy.core_fixed he x)).trans
    (mul_le_mul_of_nonneg_left (X.energy.core_contract he x) he)
  have h₃ := h₁.trans (mul_le_mul (X.energy.core_contract he x) h₂
    (norm_nonneg _) (norm_nonneg _))
  change ‖X.fields.susy.Q 0 a‖^2 + ‖X.fields.susy.Q 1 a‖^2 +
    (‖X.fields.susy.bar 0 a‖^2 + ‖X.fields.susy.bar 1 a‖^2) ≤ _
  rw [add_add_add_comm,← Fin.sum_univ_two
    (fun i => ‖X.fields.susy.Q i a‖^2 + ‖X.fields.susy.bar i a‖^2),
    X.fields.susy.charge_cost,mul_pow,mul_pow,Real.sq_sqrt he]
  linarith

theorem ContinuumSector.spin_cost (he : 0 ≤ e) (hu : spinRay u 0 = 1) :
    ‖X.spinBandQ e u‖ ≤ 2*Real.sqrt e ∧ ‖X.spinBandBar e u‖ ≤ 2*Real.sqrt e := by
  constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) <;> intro x
  · nlinarith [X.spin_pair_norm he hu x,sq_nonneg ‖X.spinBandBar e u x‖,
      show 0 ≤ 2*Real.sqrt e*‖x‖ by positivity]
  nlinarith [X.spin_pair_norm he hu x,sq_nonneg ‖X.spinBandQ e u x‖,
    show 0 ≤ 2*Real.sqrt e*‖x‖ by positivity]

#print axioms XuGap.combined_norm
#print axioms XuGap.ContinuumSector.spin_pair_norm
#print axioms XuGap.ContinuumSector.spin_cost

end XuGap
