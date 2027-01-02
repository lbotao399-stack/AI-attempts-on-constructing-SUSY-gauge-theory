import KernelJets.Native
import KernelJets.Tails
import KernelJets.Offset

/-! The moving normalized owner law and signed Wick readings use the same offsets in every word. The Jacobian power counts the held real coordinates. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι γ χ : Type} [Fintype ι] [Fintype γ] [Fintype χ] [DecidableEq ι]
local instance kjWickEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
open Filter Topology WickJets InteriorJets Guarded
variable {Kc ac R : ℝ} (coord : J × χ ↪ ι) (pre : Finset J)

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
    (Z₂ : Displacement chart K₁ u g₀ R D₁)
variable (V₀ : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    (s₀ : Selection γ ι K₁ u)
    {D₀ B₀ c₀ H₀ C₀ D₃ : ℝ} {J₀ : Type} [Fintype J₀]
    {A₀ : E → Matrix ι ι ℝ} {jac : chart → J₀ → E → ℝ}
    (motion : Motion K₁ u A₀ β Z₂.argument jac g₀ D₀ B₀ R D₁ c₀ H₀ C₀)
    (su : Support s₀ A₀ β Kc ac R coord pre chart)
    (move : OwnerMotion G1 V₀ K₁ u β chart D₃) (hk : 1 ≤ K₁)
    (o : RealizedOwners G1 (V₀ u) β c t chart)
    (mo : MeasuredOwners (V₀ u) chart s₀.center (fun _ => 1))

include motion su move hk o assignment mo hw pos fine base occ pr lo hi hd hh loss hc hm hv delay
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg in
theorem wick_tails (hp : 0 ≤ μ) (i k₀ : ℕ) (z : Site m) :
    let record := queries Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Fv := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) p y =>
      reading (A₀ u)⁻¹ β (fun z => split coord blocked (record ∘ t₀.2) R d₁ (Z₂.argument z)
          (fun r => generated G1 V₀ s₀ A₀ β Z₂.argument jac g₀ Z₂.held.card z r *
            unsplit Ao Cp cut (V₂ t₀) (P₂ t₀) key t₀.2 a w (C₂ t₀) y z r) p) u v
    let hit := hitCost l b (M+600) (j+(p+1)*e) ((δ+1)+1) η
    (∑' t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      ENNReal.ofReal (testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D t₀) *
        (∑ p with k₀ ≤ (fresh (record ∘ t₀.2) pre p).card,
          ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv t₀ p y z‖)) ≤
      ENNReal.ofReal (Real.exp (-(μ*k₀))) * integralPrice β Kc 2 ac R 1 e (embed coord pre) s₀.x
        (ownerProduct G1 β c t * ((4*(H₁*D₁)*multiplier l M b+((jacRate (Fintype.card J₀) K₁ c₀ H₀ C₀ + rate (Fintype.card ι) K₁ β D₀ B₀ D₁ R +
          ownerRate G1 K₁ D₃ + s₀.rate R D₁)+C₁))^e * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))) := by
  let ext := fun (t₀ : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) =>
    build Ao Cp cut key old (fun i => ⟨_,base i⟩) D t₀ a w hw assignment ha
      ((pow_pos pw 3).trans_le cap) (div_nonneg hs (pow_nonneg pw.le 3)) op sq hc
      (V₂ t₀) (P₂ t₀) (C₂ t₀) hg pr.le hd
      (offset Z₂ hg pr.le hd (pay_more (x := ∑ i, (ConnectedGas.size Ao Cp cut key old r D (t₀.2 i):ℝ))
        (p := p) (by positivity) hd))
  exact moving_tails coord pre (assemble motion s₀ coord pre su) mo.domain
    Ao Cp cut key a origin root old links blocked assignment w hw pos fine base occ
    (ownerProduct_nn G1) (generated_price G1 V₀ move hk s₀ o mo motion Z₂.held.card) pr lo hi hd hh loss hc hm v hv delay ha pp pw cap hs hb cl op pc fits hη
    pay j small ext hp i k₀ z

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.wick_tails
