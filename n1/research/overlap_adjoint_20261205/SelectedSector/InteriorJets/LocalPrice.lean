import InteriorJets.Extension
import InteriorJets.Partial
import InteriorJets.Inflate

/-! A complex coefficient below the full test weight may select any subcollection. This neighborhood estimate uses no rare event at a moved field. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Filter Topology
def Extension.valid {ι E Y : Type} [Fintype ι] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {chart : Set (ι → ℝ)}
    {N : ℕ} {u : E} {R D C P : ℝ} {target : Y → chart → ℂ}
    (ext : Extension N u R D C P target) (a : E) : Prop :=
  (∀ z k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (ext.argument z) a‖ ≤ R * D^k) ∧
  (∀ z k, k ≤ N → ∑ y, ‖iteratedFDeriv ℝ k (ext.value y z) a‖ ≤ C^k * P)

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
local instance localJetSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (pre : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord pre) d x ratio score chart)

open SignedRows RetainedPaths ConnectedGas PhysicalKeys
open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α s q W Bp δ h η : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I : Type} [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α (Fin N) Out) (Cp : Paths chart α (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter Ao Cp cut → chains (l*m)}

variable [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (Site m)) (assignment : assigned Ao Cp cut U X Z r D)
    (mo : MeasuredOwners V1 chart ratio score)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    {μ d₁ D₁ H₁ C₁ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ e p : ℕ} {u : E}
    (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hd : 0 ≤ D₁) (hh : 1 ≤ H₁) (loss : controls χ K₁ d₁ H₁) (hc : 0 ≤ C₁)
    (hm : e ≤ K₁) (v : Fin e → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (delay : 2*ac*Kc*Fintype.card χ +
      4*(μ + Real.log ((2*(b:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)

omit [DecidableEq J] in
include o data assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv in
theorem local_price (hs : 0 ≤ s) (hbare : 0 ≤ h)
    (t₀ : orders (PhysicalKeys.roster Ao Cp cut key s q h)) (ext :
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y))
    {center : E} (bounds : ∀ᶠ c in 𝓝 center, ext.valid c)
    (L : Finset (picks (queries Ao Cp cut key old origin M b r links X D ∘ t₀.2)))
    (y : Finset Out) (j i : ℕ) (z : Site m)
    (coef : ℂ) (mask : ‖coef‖ ≤ testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) :
    let record := queries Ao Cp cut key (s := s) (q := q) (h := h) old origin M b r links X D
    ‖(coef * ∑ p ∈ L, ∫ z, selected G1 V1 β Q ratio score chart
        (entry coord blocked (record ∘ t₀.2) ext.argument center ext.value v R d₁ p y) z)‖ ≤
      (∫ z, ‖selected G1 V1 β Q ratio score chart (fun _ => 1) z‖) *
        ((4*(H₁*D₁)*multiplier l M b+(C₁+1))^K₁ *
        wholePrice (enlarged Ao Cp cut key old origin (M+600) b r X D) z b
          (net Ao Cp cut key D w) (ConnectedGas.size Ao Cp cut key old r D)
          (j+(p+1)*K₁) (δ+1) i t₀) := by
  intro record
  let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
  have hf := fee_nn Ao Cp cut key w hw hs hbare D t₀
  have hs₀ : 0 ≤ size := by unfold size; positivity
  have hH := zero_le_one.trans hh
  have h₁ : 0 ≤ D₁*(size+1)^p := by positivity
  have h₂ : 0 ≤ C₁*(size+1)^(p+1) := by positivity
  have price := partial_bound G1 V1 coord pre o data mo blocked (record ∘ t₀.2) pr lo hi
    ext.argument center ext.smooth ext.measured ext.value ext.smoothValue ext.measuredValue
    hm v hv h₁ hh loss h₂ hf bounds L y
  have hw₀ := (norm_nonneg _).trans mask
  have main := fee_moment Ao Cp cut key (δ := δ) root old assignment origin M j b z pos fine base occ
    links w hw hs hbare (add_nonneg hc zero_le_one) hd hH p K₁ i t₀
  rw [norm_mul]
  refine (mul_le_mul mask price (norm_nonneg _) hw₀).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (inflate hw₀ (by positivity) hc hs₀ (Nat.cast_nonneg _) hf hm main)
    (integral_nonneg fun _ => norm_nonneg _)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.Extension.valid
#print axioms XuGap.InteriorJets.local_price
