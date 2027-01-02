import InteriorJets.Grouped
import InteriorJets.Bound

/-! Positive bound for the contracted held derivatives on one selected chart, retaining a separate weight for the distinct new representatives. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance integJetSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old U : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

variable (mo : MeasuredOwners V1 chart ratio score)
    {T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N n : ℕ}
    (blocked : Seed → Finset T) (g : Fin n → Record T J)
    {d₁ : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (Z : chart → E → ι → ℝ) (u : E)
    (dz : ∀ z, ContDiff ℝ N (Z z)) (mz : ∀ y, Measurable (fun z => Z z y))
    (center : ∀ z, Z z u = z.val)
    (f : Out → chart → E → ℂ)
    (df : ∀ y z, ContDiff ℝ N (f y z)) (mf : ∀ y v, Measurable (fun z => f y z v))
    {m : ℕ} (hm : m ≤ N) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    {D₁ H₁ C₁ P : ℝ} (hd : 0 ≤ D₁) (hh : 1 ≤ H₁)
    (loss : controls χ N d₁ H₁) (hc : 0 ≤ C₁) (hp : 0 ≤ P)
    (bz : ∀ z k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Z z) u‖ ≤ R * D₁^k)
    (price : ∀ z k, k ≤ N → ∑ y, ‖iteratedFDeriv ℝ k (f y z) u‖ ≤ C₁^k * P)

include o data mo pr lo hi dz mz center df mf hm hv hd hh loss hc hp bz price in
theorem integrated (μ : ℝ) :
    let Fv := fun p => selectedPayload G1 V1 β ratio score chart
      (entry coord blocked g Z u f v R d₁ p)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let q := factor (Fintype.card χ) Kc ac R μ
    let cost := (4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁)^m * P
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv p y z‖) ≤
      ENNReal.ofReal (Real.exp (q * (guards g \ old).card)) *
        integralPrice β Kc Dc ac R S k (embed coord old) x (ownerProduct G1 β c t * cost) := by
  intro Fv ρ q cost
  have hn : 0 ≤ cost := by
    unfold cost
    have h := zero_le_one.trans hh
    positivity
  exact grouped_estimate G1 V1 coord old o data mo g
    (entry coord blocked g Z u f v R d₁)
    (entry_measured coord blocked g Z u dz mz f df mf hm v R d₁)
    hn (entry_price coord blocked g pr lo hi Z u dz f df hm v hv hd hh loss bz price)
    (entry_support coord blocked g pr lo Z u dz center f v) μ

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.integrated
