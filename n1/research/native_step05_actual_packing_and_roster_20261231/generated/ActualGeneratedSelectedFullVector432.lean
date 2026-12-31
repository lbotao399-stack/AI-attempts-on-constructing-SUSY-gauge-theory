import ActualGeneratedFullVector432
import OriginalActualGeneratedComponentIntegrated851

/-! Complete finite selected physical payload, retaining the literal
original generated owner queries, frozen factors, ratios, score and
rare mask, with all actual Wick output coefficients at once.
No new coefficient oracle or separate selected chart. -/
noncomputable section
namespace XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators ENNReal
open MeasureTheory Matrix
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
  ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851
  ActualWickGeneratedBase851 ActualRecordPathAssignments851
  ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
  ActualSeedOwnerCardinality851 ActualSelectedEnergyRoster851
  ActualInnerUnionReserve851 NativeSchwartz ActualExteriorCoefficientRead851

variable {Y Seed F B C K A H Fr De Tag Pr Z Out SK : Type}
  [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B]
  [Fintype C] [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag]
  [Fintype Pr] [DecidableEq C] [LinearOrder Out] [Fintype SK]
variable {n : ℕ} {O : Fin n → Type} [∀ i,Fintype (O i)]
  {PT : (i : Fin n) → SK → Type} [∀ i j,Fintype (PT i j)]

/-- The same literal actual rare masked Wick vector, before the
existing actualClippedWickValue chooses an output coordinate. -/
def actualClippedWickVector
    (W : ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
    (rare : Z → Prop) (z : Z) : ExteriorAlgebra ℂ (Out →₀ ℂ) := by
  classical
  exact if rare z then W.scalar z • originalActualBaseVector (W.openCoeff z)
    (fun i j => W.pairCoeff z i (W.key j)) W.target W.h else 0

theorem actualClippedWickVector_coeff
    (W : ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
    (rare : Z → Prop) (z : Z) (out : Finset Out) :
    actualOutputCoefficient out (actualClippedWickVector W rare z) =
      actualClippedWickValue {W with out:=out} rare z := by
  classical
  by_cases hr : rare z
  · simp [actualClippedWickVector,actualClippedWickValue,hr,map_smul,
      smul_eq_mul,originalActualBaseVector_coeff]
  · simp [actualClippedWickVector,actualClippedWickValue,hr]

section Selected
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype χ]
variable (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B)
  (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V : ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C)
  (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W : ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))

/-- Scalar mandatory owner/likelihood/frozen/ratio/score product is
literally originalFullSelectedActualPayload851 with base=1. The
complete Wick vector is multiplied once on the SAME held argument. -/
def actualGeneratedSelectedVector (β : ℂ) (ratio : γ → (ι→ℝ) → ℂ)
    (score : (ι→ℝ) → ℂ) (e : κ×χ↪ι) (R : ℝ) (z : ι→ℝ) :
    ExteriorAlgebra ℂ (Out →₀ ℂ) :=
  (originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
    (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio
    (fun _ => 1) score z) •
    actualClippedWickVector W (fun z => ∀ j : κ,R^2≤∑ c : χ,(z (e (j,c)))^2) z

/-- Every exact output coefficient is the EXISTING original selected
payload on the same physical held draw, changing only the output
basis coordinate, not any actual owner, row or marker. -/
theorem actualGeneratedSelectedVector_coeff (β : ℂ)
    (ratio : γ → (ι→ℝ) → ℂ) (score : (ι→ℝ) → ℂ)
    (e : κ×χ↪ι) (R : ℝ) (z : ι→ℝ) (out : Finset Out) :
    actualOutputCoefficient out (actualGeneratedSelectedVector G V W β ratio score e R z) =
      actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z := by
  classical
  rw [actualGeneratedSelectedVector,map_smul,actualClippedWickVector_coeff]
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  change _ = _
  simp only [smul_eq_mul,mul_one]
  ring

/-- Exact finite fixed-output absolute coefficient sum after the same
selected Gaussian density. All coefficients come from ONE complete
vector and ONE held gauge/noise argument. Each scalar bound is the
existing actualGeneratedFullSelectedIntegrated with out varied only.
No uniformity as observation dimension grows is asserted. -/
theorem actualSelectedFullVector_l1_bound [Fintype Out]
    (β : ℂ) (ratio : γ → (ι→ℝ) → ℂ) (score : (ι→ℝ) → ℂ)
    (e : κ×χ↪ι) (R : ℝ) (Q : Matrix ι ι ℝ)
    (price : ENNReal)
    (hmeas : ∀ out : Finset Out, AEMeasurable (fun z : ι→ℝ =>
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z *
        actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z‖))
    (hbound : ∀ out : Finset Out,
      (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z *
        actualGeneratedSelectedPayload G V {W with out:=out} β ratio score e R z‖) ≤ price) :
    (∫⁻ z, ∑ out : Finset Out,
      ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z *
        actualOutputCoefficient out (actualGeneratedSelectedVector G V W β ratio score e R z)‖) ≤
      ∑ _ : Finset Out, price := by
  classical
  simp_rw [actualGeneratedSelectedVector_coeff]
  rw [MeasureTheory.lintegral_finsetSum' _ (fun out _ => hmeas out)]
  exact Finset.sum_le_sum (fun out _ => hbound out)

#print axioms actualSelectedFullVector_l1_bound
#print axioms actualClippedWickVector_coeff
#print axioms actualGeneratedSelectedVector_coeff
end Selected
end XuGap.ActualGeneratedComponentIntegrated851
