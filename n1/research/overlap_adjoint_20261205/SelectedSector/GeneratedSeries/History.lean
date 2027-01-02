import GeneratedSeries.Live

/-! A common finite-stage estimate for every live injection. The entire optional ratio family uses the same primitive data and the same carrier. -/
namespace XuGap.GeneratedSeries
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

def Series (liveSet : Finset X) (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
    (β : ℂ) (g t Kc : ℝ) : Prop :=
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
    let F := fun u z => Q z * summand G V W e R U P j β g loc score u z
    let f := fun z => Q z * resummed G V W e R U P j β g loc score z
    (∀ u, Integrable (F u)) ∧ Summable (fun u => ∫ z, ‖F u z‖) ∧
      Integrable f ∧ HasSum (fun u => ∫ z, F u z) (∫ z, f z) ∧
      (∑' u, ∫ z, ‖F u z‖) ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp (Real.exp (2+8*Kc) * (∑' q, ratioPrice U P j β g loc q)) ∧
      Transfer (ActiveLaw.active liveSet (actualSymCovariance U P)) (GaussianProjection.lift loc live)
      β g (summand G V W e R U P j β g loc score) (resummed G V W e R U P j β g loc score)

theorem series (p : (actualSymCovariance U P).PosDef) (hb : 0 < β.re) (hg : 0 < g)
    (pos : 0 < Kc) (cmp : Components U P j β g t Kc)
    (v : ∀ {I : Type} [Fintype I] [DecidableEq I] (loc : I ↪ X), All U P j β g loc D) :
    Series liveSet U P j β g t Kc := by
  intro Y Seed F B C K A H Fr De Tag Pr Out SK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n O _ PT _ ι κ χ _ _ _ _ G V W e R loc live score c s b scalarCap S k d
  obtain ⟨i,u,f,h,w⟩ := integral G V W e R U P j β g loc score (v loc) pos cmp d
  exact ⟨i,u,f,h,w,moved G V W e R U P j β g loc score (v loc) pos cmp d live p hb hg⟩

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.Series
#print axioms XuGap.GeneratedSeries.series
