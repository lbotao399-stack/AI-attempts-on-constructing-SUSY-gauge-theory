import GeneratedRatios.Integrated

/-! At the physical real coupling the receiver uses precisely the inherited Gaussian. Neither the covariance nor the density is an additional input. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
open ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
open ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ActualPrincipalGramSpectral851 (actualWindow)
variable {Y Seed F B C K A H Fr De Tag Pr Out SK : Type}
  [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
  [LinearOrder Out] [Fintype SK]
variable {n : ℕ} {O : Fin n → Type} [∀ i, Fintype (O i)]
  {PT : (i : Fin n) → SK → Type} [∀ i j, Fintype (PT i j)]
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
  (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
  (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
  (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
  (e : κ × χ ↪ ι) (R : ℝ)
variable {X : Type} [Fintype X] [DecidableEq X] (U : Matrix X X ℝ)
  (P : NativeWindowRoster X) (j : X → ℝ) (β : ℂ) (g : ℝ) (loc : ι ↪ X)
  (lab : γ ↪ RatioLabel X ι) (score : (ι → ℝ) → ℂ)
variable {c t s b scalarCap S : ℝ} {k : ℕ}
variable {M Kc : ℝ}

theorem real (hg : 0 < g) (cap : RatioWords.Marginal U P M Kc)
    (joint : RatioWords.Joint U P j (((g^2)⁻¹ : ℝ) : ℂ) g loc lab Kc)
    (d : Primitives G V W (((g^2)⁻¹ : ℝ) : ℂ) score c t s b scalarCap S k) :
    let C₀ := actualWindow (actualSymCovariance U P) loc
    volume.withDensity (fun z => ENNReal.ofReal
      ‖MagneticGrid.originalJoinedDensity944 (g^2 • C₀⁻¹) (((g^2)⁻¹ : ℝ) : ℂ) z‖) =
      originalGaussianMeasure944 C₀⁻¹ ∧
    Estimate G V W e R U P j (((g^2)⁻¹ : ℝ) : ℂ) g loc lab score c t s b scalarCap S k Kc := by
  have p : 0 < (g^2)⁻¹ := by positivity
  have r := integrated G V W e R U P j _ g loc lab score d (y:=1) hg p cap
    (by change ((g^2)⁻¹*g^2)⁻¹ ≤ 1; rw [inv_mul_cancel₀ (by positivity),inv_one])
    (by rw [one_mul]; exact joint.1)
  rw [one_mul] at r
  exact ⟨real_measure (cap.2 loc).1.inv hg,r⟩

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.real
