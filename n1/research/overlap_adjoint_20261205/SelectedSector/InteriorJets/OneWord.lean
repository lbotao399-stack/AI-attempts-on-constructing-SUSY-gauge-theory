import InteriorJets.Calculation
import InteriorJets.Fee
import Guarded.TwoTails
import Guarded.Threshold

/-! One differentiated word on its actual enlarged cover. The delay and the spare exponential unit do not depend on the derivative order. -/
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
local instance oneWordJetSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

include o data assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv delay in
theorem one_word (hs : 0 ≤ s) (hbare : 0 ≤ h) (j i : ℕ) (z : Site m)
    (t₀ : orders (PhysicalKeys.roster Ao Cp cut key s q h)) (ext :
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y)) :
    let region := enlarged Ao Cp cut key old origin (M+600) b r X D
    let record := queries Ao Cp cut key (s := s) (q := q) (h := h) old origin M b r links X D
    let Fv := fun p y => selected G1 V1 β Q ratio score chart
      (entry coord blocked (record ∘ t₀.2) ext.argument u ext.value v R d₁ p y)
    let W₀ := testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀
    ENNReal.ofReal W₀ * (∑ p, ENNReal.ofReal
        (Real.exp (μ*((fresh (record ∘ t₀.2) pre p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv p y z‖) ≤
      ENNReal.ofReal ((4*(H₁*D₁)*multiplier l M b+C₁)^e *
        wholePrice region z b (net Ao Cp cut key D w)
          (ConnectedGas.size Ao Cp cut key old r D) (j+(p+1)*e) (δ+1) i t₀) *
      integralPrice β Kc Dc ac R S k (embed coord pre) x (ownerProduct G1 β c t) := by
  intro region record Fv W₀
  let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
  have hf := fee_nn Ao Cp cut key w hw hs hbare D t₀
  have hs₀ : 0 ≤ size := by unfold size; positivity
  have hH := zero_le_one.trans hh
  have h₁ : 0 ≤ D₁*(size+1)^p := by positivity
  have h₂ : 0 ≤ C₁*(size+1)^(p+1) := by positivity
  have hw₀ : 0 ≤ W₀ := testWeight_nn Ao Cp cut key old origin _ j b z i X D t₀
  have prod : 0 ≤ (4*(H₁*(D₁*(size+1)^p)) *
      (∑ n, (((record ∘ t₀.2) n).guards.length:ℝ)) + C₁*(size+1)^(p+1))^e *
      fee Ao Cp cut key w D t₀ := by positivity
  have total := (calculation G1 V1 coord pre o data mo blocked (record ∘ t₀.2) pr lo hi
    h₁ hh loss h₂ hf ext hm v hv μ).2.2.2
  have bound : factor (Fintype.card χ) Kc ac R μ * (2*(b:ℝ)+1)^4 *
      Fintype.card (Site l × Fin 4) ≤ 1 := by
    rw [directions,threshold]
    exact Or.inr delay
  have step := one_unit b region t₀.2 record (links.trans (location l m origin))
    (fun _ => Finset.Subset.refl _) (fun _ => within origin links M b _) pre
    (show 0 ≤ factor (Fintype.card χ) Kc ac R μ from (Real.exp_pos _).le) bound
  refine (mul_le_mul_right total _).trans ?_
  rw [one_factor coord pre β Kc Dc ac R S k x _ prod,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul hw₀,← ENNReal.ofReal_mul (mul_nonneg hw₀ (Real.exp_pos _).le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step hw₀) prod).trans
    (fee_moment Ao Cp cut key (δ := δ) root old assignment origin M j b z pos fine base occ
      links w hw hs hbare hc hd hH p e i t₀)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.one_word
