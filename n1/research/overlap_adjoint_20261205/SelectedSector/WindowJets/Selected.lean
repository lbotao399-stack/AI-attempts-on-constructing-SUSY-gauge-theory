import WindowJets.Eliminate

/-! The signed physical series on the original selected affine data. All occurrences, signs, guards and paired exterior tests are retained. Global auxiliary extensions have disappeared. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open HeldChart KernelJets GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq ι]
local instance windowWickEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
open Filter Topology WickJets InteriorJets Guarded
variable {Kc ac R : ℝ} (order : J × Fin 3 ≃ ι) (pre : Finset J)

open SignedRows RetainedPaths ConnectedGas PhysicalKeys
open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α α₀ ε D₂ s q W Bp δ h η : ℝ} (spare : α ≤ α₀) {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I : Type} [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α₀ (Fin N) Out) (Cp : Paths chart α₀ (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter (reduce Ao spare) (reduce Cp spare) cut → chains (l*m)}

variable [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (Site m)) (assignment : assigned (reduce Ao spare) (reduce Cp spare) cut U X Z r D)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    {μ d₁ H₁ C₁ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ : ℕ} {u : E}
    (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hh : 1 ≤ H₁) (loss : controls (Fin 3) K₁ d₁ H₁) (hc : 0 ≤ C₁)
    (v : Fin 1 → E) (hv : ∀ i, ‖v i‖ ≤ 1)

variable (ha : 0 ≤ α) (pp : 0 ≤ δ) (pw : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (pc : Cp.cap (Bp*W^2))
    (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (hη : 0 ≤ η)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+K₁) ((δ+1)+1) η ≤ 1)
    (sq : squareRows Cp.price q)
    {g₀ : ℝ} (hg : 0 < g₀)
    (hr : 0 ≤ D₂) (hε : 0 < ε) (gap : (K₁:ℝ)*ε ≤ α₀-α) (marks : D₂*(1+ε⁻¹) ≤ C₁)
    (V₂ : Walks Ao K₁ u D₂) (P₂ : Walks Cp K₁ u D₂)
    (C₂ : Coefficients a K₁ u C₁ w)
variable (V₀ : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    (s₀ : Selection γ ι K₁ u)
    {D₃ y₀ : ℝ} {G F₀ : Type} [Fintype G] [Fintype F₀] [DecidableEq G] [HasContDiffBump E]
    (W₀ : Sprint19.Windows ι G) (rows : E → Sprint19.Rows G F₀)
    (held : Finset J) (copy : E → J → ActualFiniteSU2OverlapU01.SU2)
    (input : Native K₁ u W₀ rows copy t y₀ g₀ R Kc β)
    (bound : HeldChart.domain order held u (offsets W₀ rows order) g₀ chart)
    (re : 0 < β.re) (test : Test order s₀ pre Kc ac R chart)
    (move : OwnerMotion G1 V₀ K₁ u β chart D₃) (hk : 1 ≤ K₁)
    (o : RealizedOwners G1 (V₀ u) β c t chart)
    (mo : MeasuredOwners (V₀ u) chart s₀.center (fun _ => 1))

include input bound re test move hk o assignment mo hw pos fine base occ pr lo hi hh loss hc hv
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg hr hε gap marks in
theorem selected_series
    (L : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Finset (picks (queries (reduce Ao spare) (reduce Cp spare) cut key old origin M b r links X D ∘ t₀.2)))
    (y : Finset Out) (i : ℕ) (z : Site m)
    (coef : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h) → ℂ)
    (mask : ∀ t₀, ‖coef t₀‖ ≤
      testWeight (reduce Ao spare) (reduce Cp spare) cut key old origin (M+600) j b r z δ i X D t₀) :
    let record := queries (reduce Ao spare) (reduce Cp spare) cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Bv := fun (t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h))
      (z₀ : chart) (w₀ : E) => ordered (reduce (V₂.evaluate w₀) spare) (reduce (P₂.evaluate w₀) spare)
        cut key (fun z i => C₂.value z i w₀) t₀.2 z₀ y
    let f := fun t₀ p => payload G1 V₀ s₀ order.toEmbedding blocked (record ∘ t₀.2) R d₁ p (Bv t₀) β
    Reading order held u copy β g₀ L coef (offsets W₀ rows order) (fun w₀ => y₀ • W₀.cov (rows w₀)) f v := by
  intro record Bv f
  apply input.apply order held re s₀ pre L coef f v bound test
  intro mean A₀ D₀ B₀ bd hV apos d₀ b₀ data su
  exact HeldChart.physical_series G1 order pre spare Ao Cp cut key a origin root old links blocked
    assignment w hw pos fine base occ pr lo hi hh loss hc v hv ha pp pw cap hs hb cl op pc fits hη
    pay j small sq hg hr hε gap marks V₂ P₂ C₂ V₀ s₀ held copy mean bd hV apos re d₀ b₀ data su
    move hk o mo L y i z coef mask

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.selected_series
