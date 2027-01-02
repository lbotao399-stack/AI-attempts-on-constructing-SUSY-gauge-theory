import RatioGas.Physical

/-! The original normalized density, owner product, score, Wick paths and rare-event integral with the connected ratio sum on its full projected support. -/
namespace XuGap.RatioGas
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

open scoped Classical
open MayerSeries GeneratedRatios MagneticGrid
variable {Kc D : ℝ}
variable (a : All U P j β g loc D) (pos : 0 < Kc)
  (cmp : Components U P j β g t Kc)
  (d : Primitives G V W β score c t s b scalarCap S k)
variable {liveSet : Finset X} (live : ∀ i, loc i ∈ liveSet)
    (p : (actualSymCovariance U P).PosDef) (hb : 0 < β.re) (hg : 0 < g)

open GeneratedSeries (summand resummed)
open RatioSupport (support)
open ActualNativeFaceSelectorBall851 (Site)
variable {m : ℕ} [NeZero m] {r H₀ : ℕ} (π : X → Site m) {α L₀ : ℝ}
  (ha : 0 ≤ α) (u : Control (support π H₀ r loc) r
    (fun q => Real.exp (2+8*Kc)*ratioPrice U P j β g loc q) α L₀)

include a pos cmp d ha u in
theorem integrated :
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun v z => Q z * summand G V W e R U P j β g loc score v z
    let C₀ := GeneratedSeries.cost G W e R β c t s b scalarCap S k Kc
    (∀ v, Integrable (F v)) ∧
      Bounds (support π H₀ r loc) r (fun v => ∫ z, ‖F v z‖) α L₀ C₀ ∧
      Bounds (support π H₀ r loc) r (fun v => ‖∫ z, F v z‖) α L₀ C₀ := by
  intro Q F C₀
  have m := GeneratedSeries.member G V W e R U P j β g loc score a pos cmp d
  have h : 0 ≤ C₀ := ENNReal.toReal_nonneg
  exact ⟨fun v => (m v).1,Control.bounds _ _ _ ha _ (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun v => (m v).2) h u,Control.bounds _ _ _ ha _ (fun _ => norm_nonneg _)
      (fun v => (norm_integral_le_integral_norm _).trans (m v).2) h u⟩

include a pos cmp d ha u in
theorem active (v : GeneratedSeries.Transfer (ActiveLaw.active liveSet (actualSymCovariance U P))
      (GaussianProjection.lift loc live) β g (summand G V W e R U P j β g loc score)
      (resummed G V W e R U P j β g loc score)) :
    let Q := originalJoinedDensity944
      (g^2 • (ActiveLaw.active liveSet (actualSymCovariance U P))⁻¹) β
    let F := fun w z => Q z * summand G V W e R U P j β g loc score w
      (z ∘ GaussianProjection.lift loc live)
    Bounds (support π H₀ r loc) r (fun w => ‖∫ z, F w z‖) α L₀
      (GeneratedSeries.cost G W e R β c t s b scalarCap S k Kc) := by
  intro Q F
  have m := (integrated G V W e R U P j β g loc score a pos cmp d π ha u).2.2
  have eq := v.2.2.2.2.2.1
  dsimp only [F,Q]
  simp_rw [eq]
  exact m

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.integrated
#print axioms XuGap.RatioGas.active
