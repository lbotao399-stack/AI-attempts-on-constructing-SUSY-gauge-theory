import GeneratedRatios.Real

/-! A common estimate for every component supplied with actual primitive data on the given selected law. -/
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
variable {X : Type} [Fintype X] [DecidableEq X] {U : Matrix X X ℝ} {P : NativeWindowRoster X}
  {j : X → ℝ} {β : ℂ} {g t M Kc y : ℝ}

def Components (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
    (β : ℂ) (g t Kc : ℝ) : Prop :=
  ∀ {Y Seed F B C K A H Fr De Tag Pr Out SK : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    [LinearOrder Out] [Fintype SK]
    {n : ℕ} {O : Fin n → Type} [∀ i, Fintype (O i)]
    {PT : (i : Fin n) → SK → Type} [∀ i j, Fintype (PT i j)]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
    (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (loc : ι ↪ X) (lab : γ ↪ RatioLabel X ι)
    (score : (ι → ℝ) → ℂ) {c s b scalarCap S : ℝ} {k : ℕ},
    Primitives G V W β score c t s b scalarCap S k →
      Estimate G V W e R U P j β g loc lab score c t s b scalarCap S k Kc

theorem components (hg : 0 < g) (hb : 0 < β.re) (cap : RatioWords.Marginal U P M Kc)
    (le : (β.re*g^2)⁻¹ ≤ y)
    (small : ∀ {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
      (loc : ι ↪ X) (lab : γ ↪ RatioLabel X ι), RatioWords.Small U P j β g loc lab (y*Kc)) :
    Components U P j β g t (y*Kc) := by
  intro Y Seed F B C K A H Fr De Tag Pr Out SK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n O _ PT _ γ ι κ χ _ _ _ _ _ G V W e R loc lab score c s b scalarCap S k d
  exact integrated G V W e R U P j β g loc lab score d hg hb cap le (small loc lab)

theorem physical (hg : 0 < g) (cap : RatioWords.Marginal U P M Kc)
    (joint : ∀ {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
      (loc : ι ↪ X) (lab : γ ↪ RatioLabel X ι),
      RatioWords.Joint U P j (((g^2)⁻¹ : ℝ) : ℂ) g loc lab Kc) :
    Components U P j (((g^2)⁻¹ : ℝ) : ℂ) g t Kc := by
  intro Y Seed F B C K A H Fr De Tag Pr Out SK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n O _ PT _ γ ι κ χ _ _ _ _ _ G V W e R loc lab score c s b scalarCap S k d
  exact (real G V W e R U P j g loc lab score hg cap (joint loc lab) d).2

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Components
#print axioms XuGap.GeneratedRatios.components
#print axioms XuGap.GeneratedRatios.physical
