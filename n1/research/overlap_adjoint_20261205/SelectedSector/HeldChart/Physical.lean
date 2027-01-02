import HeldChart.Absolute
import HeldChart.Motion
import HeldChart.Variation
import KernelJets.PathSeries

/-! The actual normalized complex law on the moving physical observations. All signed words and picks are integrable in one neighborhood. Guard tests and held changes use the same ordering. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open KernelJets GroupedPaths Filter Topology WickJets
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
local instance hcWickEq (sites : Seed → Finset Y) (r : ℝ) :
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
    {D₀ B₀ D₃ : ℝ} {A₀ : E → Matrix ι ι ℝ}
    (held : Finset J) (copy : E → J → ActualFiniteSU2OverlapU01.SU2) (mean : E → J → Fin 3 → ℝ)
    (bound : domain order held u mean g₀ chart)
    (hV : Copies K₁ held u copy mean g₀ R)
    (apos : ∀ w, (A₀ w).PosDef) (re : 0 < β.re) (d₀ : 0 ≤ D₀) (b₀ : 0 ≤ B₀)
    (data : ∀ᶠ w in 𝓝 u,
      (∀ i l, priced K₁ w D₀ B₀ (fun x => A₀ x i l)) ∧ (∀ i l, ‖(A₀ w)⁻¹ i l‖ ≤ B₀))
    (su : Support s₀ A₀ β Kc ac R order.toEmbedding pre chart)
    (move : OwnerMotion G1 V₀ K₁ u β chart D₃) (hk : 1 ≤ K₁)
    (o : RealizedOwners G1 (V₀ u) β c t chart)
    (mo : MeasuredOwners (V₀ u) chart s₀.center (fun _ => 1))

include bound hV apos re d₀ b₀ data su move hk o assignment mo hw pos fine base occ pr lo hi hh loss hc hv
  ha pp pw cap hs hb cl op pc fits hη pay small sq hg hr hε gap marks in
theorem physical_series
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
    let Fv := fun t₀ p => fixedLaw order held u copy mean A₀ β g₀ (f t₀ p)
    (∀ᶠ w₀ in 𝓝 u, ∀ t₀ p,
      IntegrableOn (fun y₀ => MagneticGrid.originalJoinedDensity944 (A₀ w₀)⁻¹ β y₀ *
        live order held u copy mean g₀ (f t₀ p) w₀ y₀)
        (observed order held u copy mean g₀ chart w₀)) ∧
    Summable (value order held u copy mean A₀ β L coef f g₀ u) ∧
      Summable (jets u A₀ β L coef Fv v u) ∧
      HasDerivAt (fun x : ℝ => ∑' t₀, value order held u copy mean A₀ β L coef f g₀ (u + x • v 0) t₀)
        (∑' t₀, jets u A₀ β L coef Fv v u t₀) 0 := by
  intro record Bv f Fv
  obtain ⟨T,Dv,Da,ht,lt,hd,hb',scale,hc',hm⟩ := hV.rates
  obtain ⟨C₀,h0⟩ := control K₁
  let Z₂ := transport order held u copy mean bound h0 ht lt hd hb' scale hc' hm
  have hZ := reads order held u copy mean bound h0 ht lt hd hb' scale hc' hm
  have dim : Z₂.held.card = 3*held.card := mask_card order held
  have m₀ := motion order held u copy mean bound h0 ht lt hd hb' scale hc' hm
    apos re hg pr.le d₀ b₀ data
  have e : Fv = fun t₀ p z => split order.toEmbedding blocked (record ∘ t₀.2) R d₁ (Z₂.argument z)
      (fun w₀ => generated G1 V₀ s₀ A₀ β Z₂.argument (haar order held u copy mean g₀)
        g₀ Z₂.held.card z w₀ * Bv t₀ z w₀) p :=
    funext fun t₀ => funext fun p => payload_eq G1 V₀ s₀ order.toEmbedding blocked
      (record ∘ t₀.2) R d₁ p (Bv t₀) order held copy mean A₀ hZ dim
  constructor
  · have gv := generated_price G1 V₀ move hk s₀ o mo m₀ Z₂.held.card
    have ne := integrable_near (assemble m₀ s₀ order.toEmbedding pre su) gv
      mo.domain (ownerProduct_nn G1) (fun _ => le_rfl)
    have seen := live_data order held u copy mean hg hV.continuous A₀ β (apos u) re bound mo.domain
    filter_upwards [ne,seen] with w₀ hne hseen t₀ p
    apply (hseen (f t₀ p) (Fin.tail v)).1.mpr
    change Integrable (reading (A₀ u)⁻¹ β (Fv t₀ p) w₀ (Fin.tail v))
    rw [e]
    have hbare := (pow_pos pw 3).trans_le cap
    have meas (x : E) : Measurable (fun z => Bv t₀ z x) :=
      WickJets.measured (reduce Ao spare) (reduce Cp spare) cut (V₂.allow spare hε gap hr marks)
        (P₂.allow spare hε gap hr marks) ha x hbare key t₀.2 a w C₂ y
    obtain ⟨_,_,_,all⟩ := evaluated_price Ao Cp cut V₂ P₂ spare hε gap ha marks hr hbare
      (div_nonneg hs (pow_nonneg pw.le 3)) op sq D assignment key t₀.2 a w hw C₂
    exact bounded order.toEmbedding blocked (record ∘ t₀.2) pr lo hi m₀.measure gv.measured meas
      (Fin.tail v) mo.domain w₀ (fun z => (all y z w₀).value)
      (hne 0 (Nat.zero_le _) (Fin.tail v) (fun i => hv i.succ)) p
  apply series order held u copy mean hg hV.continuous A₀ β (apos u) re bound mo.domain L coef f Fv
    (fun _ _ => rfl) v
  rw [e]
  exact shared_derivative (e := 0) G1 order.toEmbedding pre spare Ao Cp cut key a origin root old
    links blocked assignment w hw pos fine base occ pr lo hi m₀.hl hh loss hc hk v hv
    ha pp pw cap hs hb cl op pc fits hη pay j small sq hg hr hε gap marks V₂ P₂ C₂
    Z₂ V₀ s₀ m₀ su move hk o mo L y i z coef mask

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.physical_series
