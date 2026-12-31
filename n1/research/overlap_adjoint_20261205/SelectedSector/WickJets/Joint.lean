import WickJets.Build
import InteriorJets.Joint

/-! The simultaneous center tails now apply to the actual ordered table of individual held paths and coefficients, with the held Gaussian coordinate substitution. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open InteriorJets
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
local instance wickJointSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
    (sq : squareRows Cp.price q)
    {g₀ : ℝ} (hg : 0 < g₀)
    (V₂ : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      family Ao K₁ u (C₁*((∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ))+1)^p))
    (P₂ : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      family Cp K₁ u (C₁*((∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ))+1)^p))
    (C₂ : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      Coefficients a K₁ u (C₁*((∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ))+1)^p) w)
    (Z₂ : ∀ t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      Displacement chart K₁ u g₀ R (D₁*((∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ))+1)^p))

include o data assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv delay
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg in
theorem centered (hp : 0 ≤ μ) (i k₀ : ℕ) (z : Site m) :
    let record := queries Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) p y =>
      selected G1 V1 β Q ratio score chart
        (entry coord blocked (record ∘ t₀.2) (Z₂ t₀).argument u
          (unsplit Ao Cp cut (V₂ t₀) (P₂ t₀) key t₀.2 a w (C₂ t₀)) v R d₁ p y)
    let hit := hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η
    (∑' t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      ENNReal.ofReal (testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) *
        (∑ p with k₀ ≤ (fresh (record ∘ t₀.2) pre p).card,
          ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv t₀ p y z‖)) ≤
      ENNReal.ofReal (Real.exp (-(μ*k₀))) * integralPrice β Kc Dc ac R S k (embed coord pre) x
        (ownerProduct G1 β c t * ((4*(H₁*D₁)*multiplier l M b+C₁)^e * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))) := by
  let ext := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) =>
    build Ao Cp cut key old (fun i => ⟨_,base i⟩) D t₀ a w hw assignment ha
      ((pow_pos pw 3).trans_le cap) (div_nonneg hs (pow_nonneg pw.le 3)) op sq hc
      (V₂ t₀) (P₂ t₀) (C₂ t₀) hg pr.le hd (Z₂ t₀)
  exact InteriorJets.joint G1 V1 coord pre o data Ao Cp cut key a origin root old links blocked assignment mo w hw
    pos fine base occ pr lo hi hd hh loss hc hm v hv delay ha pp pw cap hs hb cl op pc fits hη
    pay j small ext hp i k₀ z

end
end XuGap.WickJets
#print axioms XuGap.WickJets.centered
