import WickJets.Series
import WickJets.Actual

/-! Real signed series for the evaluated walks, with one common neighborhood of displacement control. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open InteriorJets
open Filter Topology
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
local instance pathsDerivativeSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
    (mo : MeasuredOwners V1 chart ratio score)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    {μ d₁ D₁ H₁ C₁ : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ e p : ℕ} {u : E}
    (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hd : 0 ≤ D₁) (hh : 1 ≤ H₁) (loss : controls χ K₁ d₁ H₁) (hc : 0 ≤ C₁)
    (hm : e < K₁) (v : Fin (e+1) → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (delay : 2*ac*Kc*Fintype.card χ +
      4*(μ + Real.log ((2*(b:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)

variable (ha : 0 ≤ α) (pp : 0 ≤ δ) (pw : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (pc : Cp.cap (Bp*W^2))
    (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (hη : 0 ≤ η)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+(p+1)*K₁) ((δ+1)+1) η ≤ 1)
    (sq : squareRows Cp.price q)
    {g₀ : ℝ} (hg : 0 < g₀)
    (hr : 0 ≤ D₂) (hε : 0 < ε) (gap : (K₁:ℝ)*ε ≤ α₀-α) (marks : D₂*(1+ε⁻¹) ≤ C₁)
    (V₂ : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Walks Ao K₁ u (D₂*((∑ i, (ConnectedGas.size (reduce Ao spare) (reduce Cp spare) cut key old r D (t₀.2 i):ℝ))+1)^p))
    (P₂ : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Walks Cp K₁ u (D₂*((∑ i, (ConnectedGas.size (reduce Ao spare) (reduce Cp spare) cut key old r D (t₀.2 i):ℝ))+1)^p))
    (C₂ : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Coefficients a K₁ u (C₁*((∑ i, (ConnectedGas.size (reduce Ao spare) (reduce Cp spare) cut key old r D (t₀.2 i):ℝ))+1)^p) w)
    (Z₂ : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Displacement chart K₁ u g₀ R (D₁*((∑ i, (ConnectedGas.size (reduce Ao spare) (reduce Cp spare) cut key old r D (t₀.2 i):ℝ))+1)^p))

omit [DecidableEq J] in
include o data assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg hr hε gap marks in
theorem paths_derivative
    (common : ∀ᶠ a in 𝓝 u, ∀ t₀ z i, i ∈ (Z₂ t₀).held → ∀ k, 1 ≤ k → k ≤ K₁ →
      ‖iteratedFDeriv ℝ k ((Z₂ t₀).offset z i) a‖ ≤
        g₀ * (R * (D₁*((∑ i, (ConnectedGas.size (reduce Ao spare) (reduce Cp spare) cut key old r D (t₀.2 i):ℝ))+1)^p)^k))
    (L : ∀ t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      Finset (picks (queries (reduce Ao spare) (reduce Cp spare) cut key old origin M b r links X D ∘ t₀.2)))
    (y : Finset Out) (i : ℕ) (z : Site m)
    (coef : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h) → ℂ)
    (mask : ∀ t₀, ‖coef t₀‖ ≤
      testWeight (reduce Ao spare) (reduce Cp spare) cut key old origin (M+600) j b r z δ i X D t₀) :
    let record := queries (reduce Ao spare) (reduce Cp spare) cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (m₀ : ℕ) (dirs : Fin m₀ → E) (t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h)) (center : E) =>
      coef t₀ * ∑ p ∈ L t₀, ∫ z, selected G1 V1 β Q ratio score chart
        (entry coord blocked (record ∘ t₀.2) (Z₂ t₀).argument center
          (fun y z c => ordered (reduce ((V₂ t₀).evaluate c) spare)
            (reduce ((P₂ t₀).evaluate c) spare) cut key (fun z i => (C₂ t₀).value z i c) t₀.2 z y) dirs R d₁ p y) z
    Summable (fun t₀ => Fv e (Fin.tail v) t₀ u) ∧
    Summable (fun t₀ => Fv (e+1) v t₀ u) ∧
    HasDerivAt (fun c : ℝ => ∑' t₀, Fv e (Fin.tail v) t₀ (u + c • v 0))
      (∑' t₀, Fv (e+1) v t₀ u) 0 := by
  have price (size : ℝ) (hn : 0 ≤ size) :
      (D₂*(size+1)^p)*(1+ε⁻¹) ≤ C₁*(size+1)^p := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right marks (by positivity)
  exact derivative G1 V1 coord pre o data (reduce Ao spare) (reduce Cp spare) cut key a origin root old links blocked assignment mo w hw
    pos fine base occ pr lo hi hd hh loss hc hm v hv ha pp pw cap hs hb cl (reduce_cap spare op) (reduce_cap spare pc) fits hη
    pay j small (reduce_square spare sq) hg
    (fun t₀ => (V₂ t₀).allow spare hε gap (by positivity) (price _ (by positivity)))
    (fun t₀ => (P₂ t₀).allow spare hε gap (by positivity) (price _ (by positivity)))
    C₂ Z₂ common L y i z coef mask

end
end XuGap.WickJets
#print axioms XuGap.WickJets.paths_derivative
