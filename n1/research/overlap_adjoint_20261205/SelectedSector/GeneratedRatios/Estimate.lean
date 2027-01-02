import GeneratedRatios.Inputs

/-! The original generated receiver with the actual precision, affine ratio, marked score and joint rare-event tail. The owner price retains the prescribed sign. -/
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

open scoped Classical

def Estimate (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
    (β : ℂ) (g : ℝ) (loc : ι ↪ X) (lab : γ ↪ RatioLabel X ι) (score : (ι → ℝ) → ℂ)
    (c t s b scalarCap S : ℝ) (k : ℕ) (Kc : ℝ) : Prop :=
  let Q := g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹
  let f := actualGeneratedSelectedPayload G V W β (selectedRatioMayer U P j β g loc lab) score e R
  let x := fun i => ratioPrice U P j β g loc (lab i)
  let B := (∏ o ∈ Finset.univ.image (originalFullSeedOwner851 G.sites G.r),
    Real.exp (-β.re*c*t^2*(nativeOwnerCount G.sites G.r o:ℝ)/2)) *
      (scalarCap*(s+2*(Real.sqrt b/W.h))^n)
  let ac := 1/(4*Kc)
  let price := ENNReal.ofReal B *
    (ENNReal.ofReal ((∏ i, x i)^4 * Real.exp ((8+16*Kc*2)*(∑ i, x i))))^(1/4:ℝ) *
    (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ) *
    (ENNReal.ofReal (S^2*((2*k).factorial:ℝ) *
      (4*(1+Kc)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
  (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
    ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2)) * price ∧
    Integrable (fun z => MagneticGrid.originalJoinedDensity944 Q β z * f z)

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Estimate
