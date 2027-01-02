import InteriorJets.Rejoin
import InteriorJets.Under

/-! Summing after actual integration yields the same signed held derivative before selection. This statement does not require a separate new-event suppression hypothesis. -/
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
local instance jetRecSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

omit [DecidableEq J] in
include o data mo pr lo hi dz mz df mf hd hh hc hp loss bounds hm hv in
theorem recover (y : Out) :
    (∑ p, ∫ z, selected G1 V1 β Q ratio score chart
      (entry coord blocked g Z u f v R d₁ p y) z) =
      ∫ z, selected G1 V1 β Q ratio score chart
        (fun a => iteratedFDeriv ℝ m (f y a) u v) z := by
  have h (p : picks g) (_ : p ∈ Finset.univ) := term_integrable G1 V1 coord old o data mo blocked g pr lo hi Z u dz mz
    f df mf hm v hv hd hh loss hc hp bounds p y
  rw [← integral_finsetSum _ h]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ chart
  · let W := selected G1 V1 β Q ratio score chart (fun _ => 1) z
    calc
      _ = ∑ p, W * entry coord blocked g Z u f v R d₁ p y ⟨z,hz⟩ :=
        Finset.sum_congr rfl fun _ _ => selected_value G1 V1 _ hz
      _ = _ := by
        rw [← Finset.mul_sum,rejoin coord blocked g pr lo hi Z u dz f df hm v,selected_value
          G1 V1 (fun a => iteratedFDeriv ℝ m (f y a) u v) hz]
  · simp [selected_zero G1 V1 _ hz]

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.recover
