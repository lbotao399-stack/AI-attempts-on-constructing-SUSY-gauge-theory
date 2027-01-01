import GeneratedSeries.Sum

/-! All finite ratio selections integrated against the normalized complex density, conditional on the same owner and path data. -/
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

include a pos cmp d in
theorem integral :
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun u z => Q z * summand G V W e R U P j β g loc score u z
    let f := fun z => Q z * resummed G V W e R U P j β g loc score z
    (∀ u, Integrable (F u)) ∧ Summable (fun u => ∫ z, ‖F u z‖) ∧
      Integrable f ∧ HasSum (fun u => ∫ z, F u z) (∫ z, f z) ∧
      (∑' u, ∫ z, ‖F u z‖) ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp (Real.exp (2+8*Kc) * (∑' q, ratioPrice U P j β g loc q)) := by
  letI := MayerSeries.countable (G:=X) (I:=ι)
  have v := total G V W e R U P j β g loc score a pos cmp d zero_le_one
  simp only [one_pow,one_mul] at v
  have w := exchange v.1 v.2.1 (fun z => (restore G V W e R U P j β g loc score a z).mul_left
    (originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β z))
  exact ⟨v.1,v.2.1,w.1,w.2,v.2.2⟩

include a pos cmp d in
theorem by_support {L : Type} (key : Finset (RatioLabel X ι) → L) :
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun u z => Q z * summand G V W e R U P j β g loc score u z
    let f := fun z => Q z * resummed G V W e R U P j β g loc score z
    let block := fun l z => ∑' u : ↑(key ⁻¹' {l}), F u z
    (∀ l, Integrable (block l)) ∧
      (∀ l, (∫ z, block l z) = ∑' u : ↑(key ⁻¹' {l}), ∫ z, F u z) ∧
      HasSum (fun l => ∫ z, block l z) (∫ z, f z) ∧
      Summable (fun l => ∫ z, ‖block l z‖) ∧
      (∑' l, ∫ z, ‖block l z‖) ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp (Real.exp (2+8*Kc) * (∑' q, ratioPrice U P j β g loc q)) := by
  letI := MayerSeries.countable (G:=X) (I:=ι)
  have v := integral G V W e R U P j β g loc score a pos cmp d
  obtain ⟨h,e,s,j,b⟩ := regroup v.1 v.2.1 (fun z =>
    (restore G V W e R U P j β g loc score a z).mul_left
      (originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β z)) key
  exact ⟨h,e,s,j,b.trans v.2.2.2.2⟩

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.integral
#print axioms XuGap.GeneratedSeries.by_support
