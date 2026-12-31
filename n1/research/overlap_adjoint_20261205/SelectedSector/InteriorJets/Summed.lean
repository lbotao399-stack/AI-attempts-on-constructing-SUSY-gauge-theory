import InteriorJets.OneWord

/-! Sum the held derivatives with the original factorial. Distinct events and the connected count consume the same two spare units as the undifferentiated bound. -/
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
local instance summedJetSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

variable (ha : 0 ≤ α) (pp : 0 ≤ δ) (pw : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (pc : Cp.cap (Bp*W^2))
    (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (hη : 0 ≤ η)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η ≤ 1)
    (ext : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
    let size := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ)
    Extension K₁ u R (D₁*(size+1)^p) (C₁*(size+1)^(p+1))
      (fee Ao Cp cut key w D t₀) (fun y z => ordered Ao Cp cut key a t₀.2 z y))

include o data assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv delay
  ha pp pw cap hs hb cl op pc fits hη pay small in
theorem summed (i : ℕ) (z : Site m) :
    let record := queries Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) p y =>
      selected G1 V1 β Q ratio score chart
        (entry coord blocked (record ∘ t₀.2) (ext t₀).argument u (ext t₀).value v R d₁ p y)
    let hit := hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η
    (∑' t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      ENNReal.ofReal (testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) *
        (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh (record ∘ t₀.2) pre p).card:ℝ))) *
          ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv t₀ p y z‖)) ≤
      integralPrice β Kc Dc ac R S k (embed coord pre) x
        (ownerProduct G1 β c t * ((4*(H₁*D₁)*multiplier l M b+C₁)^e * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))) := by
  intro record Fv hit
  have sum := decorated_tail Ao Cp cut key root old assignment origin (M+600) (j+(p+1)*e) b z
    (add_nonneg pp zero_le_one) fits pos fine hη base occ ha pw cap hs hb cl op pc w hw pay small i
  have hs' := div_nonneg hs (pow_nonneg pw.le 3)
  have hbare := ((pow_pos pw 3).trans_le cap).le
  have hp := net_nonneg Ao Cp cut key D w hw hs' hbare (q := q)
  have hH := zero_le_one.trans hh
  have hn : 0 ≤ (4*(H₁*D₁)*multiplier l M b+C₁)^e := by positivity
  refine sum_price coord pre β Kc Dc ac R S k x (ownerProduct G1 β c t) _ _ ?_ ?_
    ⟨sum.1.mul_left ((4*(H₁*D₁)*multiplier l M b+C₁)^e),?_⟩
  · exact fun t₀ => mul_nonneg hn (whole_nn _ _ _ _ hp _ _ _ _ t₀)
  · exact fun t₀ => one_word G1 V1 coord pre o data Ao Cp cut key a origin root old
      links blocked assignment mo w hw pos fine base occ pr lo hi hd hh loss hc hm v hv delay
      hs' hbare j i z t₀ (ext t₀)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left sum.2 hn

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.summed
