import InteriorJets.Integrated
import InteriorJets.Interchange

/-! A common local bound for the whole family dominates each branch in every required derivative order. The Gaussian event is imposed only at the central point. -/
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
local instance jetNearbySeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

open Filter Topology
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
    (bounds : ∀ᶠ a in 𝓝 u, (∀ z k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Z z) a‖ ≤ R * D₁^k) ∧
      (∀ z k, k ≤ N → ∑ y, ‖iteratedFDeriv ℝ k (f y z) a‖ ≤ C₁^k * P))

omit [DecidableEq J] [Fintype Seed] [DecidableEq ι] in
include pr lo hi dz df hd hh hc hp loss bounds in
theorem nearby (p : picks g) (y : Out) :
    ∀ᶠ a in 𝓝 u, ∀ z k, k ≤ N →
      ‖iteratedFDeriv ℝ k (split coord blocked g R d₁ (Z z) (f y z) p) a‖ ≤
        (1 + (4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁))^N * P := by
  filter_upwards [bounds] with a ha
  intro z k hk
  have e := held_price coord blocked g pr lo hi (Z z) a (dz z) hd hh
    (loss coord pr hd (Z z) a (dz z) (ha.1 z)) (fun y => f y z)
    (fun y => df y z) (ha.2 z) k hk
  have he := (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ p)).trans e
  refine ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)).trans he).trans ?_
  have h := zero_le_one.trans hh
  refine mul_le_mul_of_nonneg_right ?_ hp
  have pos : 0 ≤ 4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁ := by positivity
  exact (pow_le_pow_left₀ pos (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right pos) hk)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.nearby
