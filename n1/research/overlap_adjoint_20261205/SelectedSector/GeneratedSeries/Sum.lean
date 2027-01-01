import GeneratedSeries.Uniform

/-! Summing the generated absolute integrals uses the price of the scaled covariance, and the mass of the original labels. -/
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
theorem total {w : ℝ} (hw : 0 ≤ w) :
    let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
    let F := fun u z => Q z * summand G V W e R U P j β g loc score u z
    let v := fun u => w^Finset.card u * ∫ z, ‖F u z‖
    (∀ u, Integrable (F u)) ∧ Summable v ∧
      (∑' u, v u) ≤ cost G W e R β c t s b scalarCap S k Kc *
        Real.exp ((w * Real.exp (2+8*Kc)) * (∑' q, ratioPrice U P j β g loc q)) := by
  let C₀ := cost G W e R β c t s b scalarCap S k Kc
  let Q := originalJoinedDensity944 (g^2 • (actualWindow (actualSymCovariance U P) loc)⁻¹) β
  let F₀ := fun u z => Q z * summand G V W e R U P j β g loc score u z
  let x := fun q => (w * Real.exp (2+8*Kc)) * ratioPrice U P j β g loc q
  have c0 : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have h := member G V W e R U P j β g loc score a pos cmp d
  have v := subsets (b:=x) (fun _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    ((prices a).1.mul_left _)
  have le (u) : w^Finset.card u * (∫ z, ‖F₀ u z‖) ≤ C₀ * ∏ q ∈ u, x q := by
    refine (mul_le_mul_of_nonneg_left (h u).2 (pow_nonneg hw _)).trans_eq ?_
    rw [mul_left_comm,weighted]
  have hsum := v.1.mul_left C₀
  have s0 := Summable.of_nonneg_of_le (fun u => mul_nonneg (pow_nonneg hw _)
    (integral_nonneg fun _ => norm_nonneg _)) le hsum
  refine ⟨fun u => (h u).1,s0,(s0.tsum_le_tsum le hsum).trans ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (v.2.trans_eq ?_) c0
  unfold x
  rw [tsum_mul_left]

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.total
