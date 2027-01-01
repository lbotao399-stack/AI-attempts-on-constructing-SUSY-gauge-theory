import GeneratedSeries.Payload

/-! Price each term of the actual signed generated integral. All finite selections use the same non-ratio inputs. -/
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
theorem member (u : Finset (RatioLabel X ι)) :
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun z => Q z * summand G V W e R U P j β g loc score u z
    Integrable F ∧ (∫ z, ‖F z‖) ≤ cost G W e R β c t s b scalarCap S k Kc *
      charge U P j β g loc Kc u := by
  let lab : u ↪ RatioLabel X ι := Function.Embedding.subtype (· ∈ u)
  have m := cmp G V W e R loc lab score d
  refine ⟨m.2,?_⟩
  unfold charge
  rw [← Finset.prod_coe_sort u]
  exact single G V W e R U P j β g loc lab score a pos m

include d in
omit [DecidableEq ι] in
theorem measurable_member (u : Finset (RatioLabel X ι)) :
    Measurable (summand G V W e R U P j β g loc score u) :=
  payload G V W e R U P j β g loc (Function.Embedding.subtype (· ∈ u)) score
    d.obs d.paths d.measurable

include a d in
theorem measurable_total : Measurable (resummed G V W e R U P j β g loc score) := by
  letI := MayerSeries.countable (G:=X) (I:=ι)
  rw [← funext (fun z => (restore G V W e R U P j β g loc score a z).tsum_eq)]
  exact Measurable.tsum (fun u => measurable_member G V W e R U P j β g loc score d u)

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.member
#print axioms XuGap.GeneratedSeries.measurable_member
#print axioms XuGap.GeneratedSeries.measurable_total
