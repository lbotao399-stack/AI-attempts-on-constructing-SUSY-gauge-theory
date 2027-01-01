import GaussianProjection.Generated

/-! The component retains its endpoint price and is now a full active observable on the very law used in the change of variables. -/
namespace XuGap.GaussianProjection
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
open GeneratedRatios
variable {liveSet : Finset X}

def Full (liveSet : Finset X) (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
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
    (live : ∀ i, loc i ∈ liveSet) (score : (ι → ℝ) → ℂ) {c s b scalarCap S : ℝ} {k : ℕ},
    Primitives G V W β score c t s b scalarCap S k →
      Estimate G V W e R U P j β g loc lab score c t s b scalarCap S k Kc ∧
      Transport (ActiveLaw.active liveSet (actualSymCovariance U P)) (lift loc live) β g
        (actualGeneratedSelectedPayload G V W β (selectedRatioMayer U P j β g loc lab) score e R)

theorem full (p : (actualSymCovariance U P).PosDef) (hb : 0 < β.re) (hg : 0 < g)
    (v : Components U P j β g t Kc) : Full liveSet U P j β g t Kc := by
  intro Y Seed F B C K A H Fr De Tag Pr Out SK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n O _ PT _ γ ι κ χ _ _ _ _ _ G V W e R loc lab live score c s b scalarCap S k d
  have h := v G V W e R loc lab score d
  exact ⟨h,generated G V W e R U P j β g loc lab score live p hb hg d h⟩

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.Full
#print axioms XuGap.GaussianProjection.full
