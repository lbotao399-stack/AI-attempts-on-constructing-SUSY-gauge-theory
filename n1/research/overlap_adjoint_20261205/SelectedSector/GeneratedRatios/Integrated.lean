import GeneratedRatios.Estimate

/-! Substitution into the actual generated component integral. The ratio functions, diagonal expenses, Gaussian data and product measurability are all derived. -/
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

theorem integrated (d : Primitives G V W β score c t s b scalarCap S k)
    {M Kc y : ℝ} (hg : 0 < g) (hb : 0 < β.re)
    (cap : RatioWords.Marginal U P M Kc) (le : (β.re*g^2)⁻¹ ≤ y)
    (small : RatioWords.Small U P j β g loc lab (y*Kc)) :
    Estimate G V W e R U P j β g loc lab score c t s b scalarCap S k (y*Kc) := by
  obtain ⟨pos,_,bound⟩ := cap.2 loc
  obtain ⟨p,inv,upper,hK⟩ := precision pos hg hb bound cap.1 le
  have a := tilt hK
  have F := RatioWords.envelope (A:=U) (O:=P) (j:=j) (β:=β) (g:=g) (loc:=loc) lab
  exact actualGeneratedFullSelectedIntegrated G V W d.radius d.diam d.frozen
    (selectedRatioMayer U P j β g loc lab) score
    (selectedRatioF0 U P j β g loc lab) (fun z => ‖score z‖)
    (fun i => (F i).2) (selectedRatioF0_bound _ _ _ _ _ _ lab small.1) (fun _ => le_rfl)
    e R _ _ p β hb c t d.positive d.normalized d.excluded d.owner
    (fun z i p => ‖W.openCoeff z i p‖) (fun z i j p => ‖W.pairCoeff z i j p‖)
    s b scalarCap d.height d.pair_pos d.scalar_nn d.open_nn (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl) d.open_row d.pair_row d.scalar hK inv upper a.1 a.2
    (fun i => endpointMult (ratioEndpoints (lab i))) (fun i => ratioPrice U P j β g loc (lab i))
    (fun _ _ => endpointMult_nonneg _ _) (fun _ => Real.sqrt_nonneg _)
    (fun i => selectedRatioEndpointMass (lab i)) small.2 (fun i => (F i).1)
    (fun _ _ => le_rfl) k d.price d.measurable.norm (fun z => ⟨norm_nonneg _,d.growth z⟩)
    (payload G V W e R U P j β g loc lab score d.obs d.paths d.measurable)

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.integrated
