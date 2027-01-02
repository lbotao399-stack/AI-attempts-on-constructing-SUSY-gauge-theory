import GeneratedSeries.Transfer

/-! Realize the entire series of a generated component on the original active carrier. Marginal absolute integrals control the full signed sums. -/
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
variable {liveSet : Finset X} (live : ∀ i, loc i ∈ liveSet)
    (p : (actualSymCovariance U P).PosDef) (hb : 0 < β.re) (hg : 0 < g)

include a pos cmp d p hb hg in
theorem moved : Transfer (ActiveLaw.active liveSet (actualSymCovariance U P)) (GaussianProjection.lift loc live)
      β g (summand G V W e R U P j β g loc score) (resummed G V W e R U P j β g loc score) := by
  letI := MayerSeries.countable (G:=X) (I:=ι)
  have u := integral G V W e R U P j β g loc score a pos cmp d
  exact transfer (ActiveLaw.active_pos p liveSet) (GaussianProjection.lift loc live) hb hg
    (measurable_member G V W e R U P j β g loc score d)
    (measurable_total G V W e R U P j β g loc score a d)
    (restore G V W e R U P j β g loc score a) u.1 u.2.1

include a pos cmp d p hb hg in
theorem summed :
    let Q := originalJoinedDensity944 (g^2 • (ActiveLaw.active liveSet (actualSymCovariance U P))⁻¹) β
    let A := fun u z => Q z * summand G V W e R U P j β g loc score u (z ∘ GaussianProjection.lift loc live)
    let f := fun z => Q z * resummed G V W e R U P j β g loc score (z ∘ GaussianProjection.lift loc live)
    Integrable f ∧ HasSum (fun u => ∫ z, A u z) (∫ z, f z) ∧
      (∑' u, ‖∫ z, A u z‖) ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp (Real.exp (2+8*Kc) * (∑' q, ratioPrice U P j β g loc q)) ∧
      ‖∫ z, f z‖ ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp (Real.exp (2+8*Kc) * (∑' q, ratioPrice U P j β g loc q)) := by
  have t := moved G V W e R U P j β g loc score a pos cmp d live p hb hg
  obtain ⟨_,_,_,i,h,_,_,b₀⟩ := t
  have v := integral G V W e R U P j β g loc score a pos cmp d
  have bound := b₀.trans v.2.2.2.2
  refine ⟨i,h,bound,?_⟩
  exact (congrArg norm h.tsum_eq.symm).le.trans ((norm_tsum_le_tsum_norm h.summable.norm).trans bound)

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.moved
#print axioms XuGap.GeneratedSeries.summed
