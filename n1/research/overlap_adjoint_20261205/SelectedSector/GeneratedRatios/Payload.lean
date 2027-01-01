import GeneratedRatios.Mandatory

/-! The full signed selected payload is measurable from its actual row observations, resolved Wick path amplitudes and score. -/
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

structure Paths (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT)) : Prop where
  openCoeff : ∀ i p, Measurable fun z => W.openCoeff z i p
  pairCoeff : ∀ i j p, Measurable fun z => W.pairCoeff z i j p
  scalar : Measurable W.scalar

omit [Fintype Y] [DecidableEq ι] [Fintype SK] in
theorem payload (v : Observations V) (w : Paths W) (q : Measurable score) :
    Measurable (actualGeneratedSelectedPayload G V W β
      (selectedRatioMayer U P j β g loc lab) score e R) := by
  classical
  unfold actualGeneratedSelectedPayload originalFullSelectedActualPayload851
  have m := Finset.measurable_prod (originalFullMandatoryAll851 G.sites G.r G.kind G.anchors)
    (fun l _ => mandatory G V v β l)
  have f := Finset.measurable_prod G.frozen
    (fun l _ => show Measurable (actualFrozenValue V l) from v.sg.inv)
  have a := Finset.measurable_prod Finset.univ (fun i _ =>
    (RatioWords.continuous (A:=U) (O:=P) (j:=j) (β:=β) (g:=g) (loc:=loc) lab i).measurable)
  exact (((m.mul f).mul a).mul (clipped W e R w.openCoeff w.pairCoeff w.scalar)).mul q

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.Paths
#print axioms XuGap.GeneratedRatios.payload
