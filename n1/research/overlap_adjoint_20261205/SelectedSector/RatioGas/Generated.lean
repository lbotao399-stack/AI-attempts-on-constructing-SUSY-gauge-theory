import RatioGas.Integral

/-! The same physical coverage bound for the active signed integral and for the absolute marginal integral, with the inherited primitive inputs. -/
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
variable {X : Type} [Fintype X] [DecidableEq X] {U : Matrix X X ℝ} {P : NativeWindowRoster X}
  {j : X → ℝ} {β : ℂ} {g t M Kc y : ℝ}

open MayerSeries GeneratedRatios MagneticGrid
variable {D : ℝ} {liveSet : Finset X}
open RatioSupport (support)
open ActualNativeFaceSelectorBall851 (Site)
open GeneratedSeries (summand)
variable {m : ℕ} [NeZero m] {r H₀ : ℕ} (π : X → Site m) {α L : ℝ}

def Generated (π : X → Site m) (H₀ r : ℕ) (liveSet : Finset X) (U : Matrix X X ℝ)
    (P : NativeWindowRoster X) (j : X → ℝ) (β : ℂ) (g t Kc α L : ℝ) : Prop :=
  ∀ {Y Seed F B C K A H Fr De Tag Pr Out SK : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    [LinearOrder Out] [Fintype SK]
    {n : ℕ} {O : Fin n → Type} [∀ i, Fintype (O i)]
    {PT : (i : Fin n) → SK → Type} [∀ i j, Fintype (PT i j)]
    {ι κ χ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
    (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (loc : ι ↪ X) (live : ∀ i, loc i ∈ liveSet)
    (score : (ι → ℝ) → ℂ) {c s b scalarCap S : ℝ} {k : ℕ},
    Primitives G V W β score c t s b scalarCap S k →
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun v z => Q z * summand G V W e R U P j β g loc score v z
    let Q' := originalJoinedDensity944
      (g^2 • (ActiveLaw.active liveSet (actualSymCovariance U P))⁻¹) β
    let F' := fun v z => Q' z * summand G V W e R U P j β g loc score v
      (z ∘ GaussianProjection.lift loc live)
    let C₀ := GeneratedSeries.cost G W e R β c t s b scalarCap S k Kc
    Bounds (support π H₀ r loc) r (fun v => ∫ z, ‖F v z‖) α L C₀ ∧
      Bounds (support π H₀ r loc) r (fun v => ‖∫ z, F' v z‖) α L C₀

theorem generated (ha : 0 ≤ α) (pos : 0 < Kc) (cmp : Components U P j β g t Kc)
    (ser : GeneratedSeries.Series liveSet U P j β g t Kc)
    (v : ∀ {I : Type} [Fintype I] [DecidableEq I] (loc : I ↪ X), All U P j β g loc D ∧
      Control (support π H₀ r loc) r
        (fun q => Real.exp (2+8*Kc)*ratioPrice U P j β g loc q) α L) :
    Generated π H₀ r liveSet U P j β g t Kc α L := by
  intro Y Seed F B C K A H Fr De Tag Pr Out SK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n O _ PT _ ι κ χ _ _ _ _ G V W e R loc live score c s b scalarCap S k d
  have z := (ser G V W e R loc live score d).2.2.2.2.2
  obtain ⟨a,u⟩ := v loc
  exact ⟨(integrated G V W e R U P j β g loc score a pos cmp d π ha u).2.1,
    active G V W e R U P j β g loc score a pos cmp d live π ha u z⟩

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.Generated
#print axioms XuGap.RatioGas.generated
