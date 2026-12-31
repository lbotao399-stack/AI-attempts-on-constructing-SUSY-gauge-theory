import InteriorJets.Nearby

/-! The integrated selections are successive derivatives of the actual held readings along each ordered tuple of directions. No event indicator is moved or differentiated. -/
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
local instance jetUnderSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
include o data mo pr lo hi dz mz df mf hd hh hc hp loss bounds in
theorem under (p : picks g) (y : Out) {i : ℕ} (order : i < N)
    (dirs : Fin (i+1) → E) (unit : ∀ j, ‖dirs j‖ ≤ 1) :
    HasDerivAt (fun a : ℝ => ∫ z, selected G1 V1 β Q ratio score chart
      (entry coord blocked g Z (u + a • dirs 0) f (Fin.tail dirs) R d₁ p y) z)
      (∫ z, selected G1 V1 β Q ratio score chart
        (entry coord blocked g Z u f dirs R d₁ p y) z) 0 := by
  have cap := nearby coord blocked g pr lo hi Z u dz f df hd hh loss hc hp bounds p y
  have h := zero_le_one.trans hh
  exact interchange G1 V1 coord old o data mo
    (fun z => split coord blocked g R d₁ (Z z) (f y z) p)
    (fun z => split_smooth coord blocked g _ (dz z) _ (df y z) p)
    (fun a => split_measured coord blocked g Z mz f mf p y a R d₁)
    u dirs unit order (by positivity) cap

omit [DecidableEq J] in
include o data mo pr lo hi dz mz df mf hd hh hc hp loss bounds hm hv in
theorem term_integrable (p : picks g) (y : Out) :
    Integrable (selected G1 V1 β Q ratio score chart
      (entry coord blocked g Z u f v R d₁ p y)) := by
  have h := zero_le_one.trans hh
  have cap := (nearby coord blocked g pr lo hi Z u dz f df hd hh loss hc hp bounds p y).self_of_nhds
  refine scalar_integrable (B₀ := (1 + (4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁))^N * P) G1 V1 coord old o data mo _
    (entry_measured coord blocked g Z u dz mz f df mf hm v R d₁ p y) ?_ ?_
  · exact show 0 ≤ (1 + (4*(H₁*D₁)*(∑ i, ((g i).guards.length:ℝ)) + C₁))^N * P by positivity
  · exact fun z => (on_unit v hv _ u).trans (cap z m hm)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.under
#print axioms XuGap.InteriorJets.term_integrable
