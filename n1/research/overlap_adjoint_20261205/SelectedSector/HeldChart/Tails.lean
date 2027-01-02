import HeldChart.Payload
import HeldChart.Motion
import KernelJets.PathJoint

/-! All centered mixed derivatives of the same physical records have the connected and fresh tails. The chart constants are chosen before the lattice. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open KernelJets GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff Matrix.Norms.Operator
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq ι]
local instance hcTailsEq (sites : Seed → Finset Y) (r : ℝ) :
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
    {K₁ e : ℕ} {u : E}
    (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hh : 1 ≤ H₁) (loss : controls (Fin 3) K₁ d₁ H₁) (hc : 0 ≤ C₁)
    (hm : e ≤ K₁) (v : Fin e → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (delay : 2*ac*Kc*(3:ℝ) +
      4*(μ + Real.log ((2*(b:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)

variable (ha : 0 ≤ α) (pp : 0 ≤ δ) (pw : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (pc : Cp.cap (Bp*W^2))
    (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (hη : 0 ≤ η)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) (j+e) ((δ+1)+1) η ≤ 1)
    (sq : squareRows Cp.price q)
    {g₀ : ℝ} (hg : 0 < g₀)
    (hr : 0 ≤ D₂) (hε : 0 < ε) (gap : (K₁:ℝ)*ε ≤ α₀-α) (marks : D₂*(1+ε⁻¹) ≤ C₁)
    (V₂ : Walks Ao K₁ u D₂) (P₂ : Walks Cp K₁ u D₂)
    (C₂ : Coefficients a K₁ u C₁ w)
variable (V₀ : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    (s₀ : Selection γ ι K₁ u)
    {D₀ B₀ D₃ : ℝ} {A₀ : E → Matrix ι ι ℝ}
    (held : Finset J) (copy : E → J → ActualFiniteSU2OverlapU01.SU2) (mean : E → J → Fin 3 → ℝ)
    (bound : domain order held u mean g₀ chart)
    {T Dv Da C₀ : ℝ}
    (h0 : Control K₁ C₀) (ht : 0 ≤ T) (lt : T ≤ 1) (hd : 0 ≤ Dv)
    (hb' : 0 ≤ Da) (scale : T ≤ g₀*R)
    (hc' : ∀ᶠ x in 𝓝 u, ∀ i, speed K₁ x T Dv (fun w => ActualFiniteSU2OverlapU01.fundamental (copy w i)))
    (hm' : ∀ᶠ x in 𝓝 u, ∀ i ∈ held, speed K₁ x T Da (fun w => mean w i))
    (apos : ∀ w, (A₀ w).PosDef) (re : 0 < β.re) (d₀ : 0 ≤ D₀) (b₀ : 0 ≤ B₀)
    (data : ∀ᶠ w in 𝓝 u,
      (∀ i l, priced K₁ w D₀ B₀ (fun x => A₀ x i l)) ∧ (∀ i l, ‖(A₀ w)⁻¹ i l‖ ≤ B₀))
    (su : Support s₀ A₀ β Kc ac R order.toEmbedding pre chart)
    (move : OwnerMotion G1 V₀ K₁ u β chart D₃) (hk : 1 ≤ K₁)
    (o : RealizedOwners G1 (V₀ u) β c t chart)
    (mo : MeasuredOwners (V₀ u) chart s₀.center (fun _ => 1))

include bound h0 ht lt hd hb' scale hc' hm' hm delay apos re d₀ b₀ data su move hk o assignment mo hw pos fine base occ pr lo hi hh loss hc hv
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg hr hε gap marks in
theorem physical_tails (hp : 0 ≤ μ) (i k₀ : ℕ) (z : Site m) :
    let record := queries (reduce Ao spare) (reduce Cp spare) cut key (s := s/W^3) (q := q) (h := h) old origin M b r links X D
    let Bv := fun (t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h))
      (y : Finset Out) (z₀ : chart) (w₀ : E) => ordered (reduce (V₂.evaluate w₀) spare) (reduce (P₂.evaluate w₀) spare)
        cut key (fun z i => C₂.value z i w₀) t₀.2 z₀ y
    let Fv := fun t₀ p y => reading (A₀ u)⁻¹ β
      (fixedLaw order held u copy mean A₀ β g₀
        (payload G1 V₀ s₀ order.toEmbedding blocked (record ∘ t₀.2) R d₁ p (Bv t₀ y) β)) u v
    let D₁ := rate K₁ C₀ Dv + Da
    let hit := hitCost l b (M+600) (j+e) ((δ+1)+1) η
    (∑' t₀ : orders (PhysicalKeys.roster (reduce Ao spare) (reduce Cp spare) cut key (s/W^3) q h),
      ENNReal.ofReal (testWeight (reduce Ao spare) (reduce Cp spare) cut key old origin (M+600) j b r z δ i X D t₀) *
        (∑ p with k₀ ≤ (fresh (record ∘ t₀.2) pre p).card,
          ∑ y, ∫⁻ z, ENNReal.ofReal ‖Fv t₀ p y z‖)) ≤
      ENNReal.ofReal (Real.exp (-(μ*k₀))) * integralPrice β Kc 2 ac R 1 e (embed order.toEmbedding pre) s₀.x
        (ownerProduct G1 β c t * ((4*(H₁*D₁)*multiplier l M b+((jacRate held.card K₁ (density 0/2) (rate K₁ C₀ Dv) C₀ + KernelJets.rate (Fintype.card ι) K₁ β D₀ B₀ D₁ R +
          ownerRate G1 K₁ D₃ + s₀.rate R D₁)+C₁))^e * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))) := by
  intro record Bv Fv D₁ hit
  let Z₂ := transport order held u copy mean bound h0 ht lt hd hb' scale hc' hm'
  have hZ := reads order held u copy mean bound h0 ht lt hd hb' scale hc' hm'
  have dim : Z₂.held.card = 3*held.card := mask_card order held
  have m₀ := motion order held u copy mean bound h0 ht lt hd hb' scale hc' hm'
    apos re hg pr.le d₀ b₀ data
  have e₀ : Fv = fun t₀ p y => reading (A₀ u)⁻¹ β
      (fun z => split order.toEmbedding blocked (record ∘ t₀.2) R d₁ (Z₂.argument z)
      (fun w₀ => generated G1 V₀ s₀ A₀ β Z₂.argument (haar order held u copy mean g₀)
        g₀ Z₂.held.card z w₀ * Bv t₀ y z w₀) p) u v := by
    funext t₀ p y
    exact congrArg (fun f => reading (A₀ u)⁻¹ β f u v)
      (payload_eq G1 V₀ s₀ order.toEmbedding blocked
        (record ∘ t₀.2) R d₁ p (Bv t₀ y) order held copy mean A₀ hZ dim)
  rw [e₀]
  have ans := shared_tails G1 order.toEmbedding pre spare Ao Cp cut key a origin root old
    links blocked assignment w hw pos fine base occ pr lo hi m₀.hl hh loss hc hm v hv
    (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using delay)
    ha pp pw cap hs hb cl op pc fits hη pay j small sq hg hr hε gap marks V₂ P₂ C₂
    Z₂ V₀ s₀ m₀ su move hk o mo hp i k₀ z
  simp only [Fintype.card_coe] at ans
  exact ans

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.physical_tails
