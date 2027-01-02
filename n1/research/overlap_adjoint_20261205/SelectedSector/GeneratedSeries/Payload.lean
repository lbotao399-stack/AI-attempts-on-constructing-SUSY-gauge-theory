import GeneratedSeries.Cost

/-! Retain the actual physical owner and Wick product by taking the empty ratio family. Each nonempty family multiplies that same product. -/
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

def base (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (β : ℂ) (score : (ι → ℝ) → ℂ) :=
  actualGeneratedSelectedPayload G V W β (fun (_ : Empty) _ => 1) score e R

def summand (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
    (β : ℂ) (g : ℝ) (loc : ι ↪ X) (score : (ι → ℝ) → ℂ)
    (u : Finset (RatioLabel X ι)) :=
  actualGeneratedSelectedPayload G V W β
    (selectedRatioMayer U P j β g loc (Function.Embedding.subtype (· ∈ u))) score e R

def resummed (G : ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
    (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (V : ActualOwnerValues (Z:=ι → ℝ) (F:=F) (B:=B) (C:=C) (K:=K)
      (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
    (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
    (e : κ × χ ↪ ι) (R : ℝ) (U : Matrix X X ℝ) (P : NativeWindowRoster X) (j : X → ℝ)
    (β : ℂ) (g : ℝ) (loc : ι ↪ X) (score : (ι → ℝ) → ℂ)
    (z : ι → ℝ) :=
  Complex.exp (∑' q, ratioExponent U P j β g loc z q) * base G V W e R β score z

omit [Fintype SK] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem split (u : Finset (RatioLabel X ι)) (z : ι → ℝ) :
    summand G V W e R U P j β g loc score u z =
      term U P j β g loc u z * base G V W e R β score z := by
  unfold summand base actualGeneratedSelectedPayload originalFullSelectedActualPayload851 term
  simp only [Finset.prod_const_one,selectedRatioMayer,Function.Embedding.subtype_apply,
    ← Finset.prod_coe_sort u]
  ring

omit [Fintype SK] [Fintype Y] [Fintype κ] in
theorem restore (a : All U P j β g loc D) (z : ι → ℝ) :
    HasSum (fun u => summand G V W e R U P j β g loc score u z)
      (resummed G V W e R U P j β g loc score z) := by
  simp_rw [split]
  exact (all_agree a z).mul_right _

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.base
#print axioms XuGap.GeneratedSeries.summand
#print axioms XuGap.GeneratedSeries.resummed
#print axioms XuGap.GeneratedSeries.split
#print axioms XuGap.GeneratedSeries.restore
