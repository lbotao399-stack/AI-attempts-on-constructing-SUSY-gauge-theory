import GroupedPaths.NativeTransfer
import GroupedPaths.IntegratedTransfer

/-! One selected component, from integer convolution and physical link data to the integral for the joint signed Wick family. All coefficient rows use the same Gram, occupancy and chart. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C] [Fintype Out]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k e d x ratio score chart)

open OriginalActualThreeListArgumentMatrices948
variable {f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f] [DecidableEq g]
    [DecidableEq J] [LinearOrder (SignedSlot g)] {α t₀ δ e₀ r rp rm sj p w K₀ z D₀ : ℝ}
    {V : Transfer chart f g J}
    {N : ℕ} [NeZero N] {U : chart → ActualFiniteSU2OverlapU01.Config N}
    {I₀ J₁ F₀ G₀ : Type} [Fintype I₀] [Fintype J₁] [DecidableEq J₁] [Fintype F₀] [Fintype G₀]
    {X₀ : I₀ → ActualFiniteSU2OverlapU01.Site N} {Y₀ : J₁ → ActualFiniteSU2OverlapU01.Site N}
    {Z₀ : F₀ → ActualFiniteSU2OverlapU01.Site N} {T₀ : G₀ → ActualFiniteSU2OverlapU01.Site N}
    {P₀ : LiftTable α X₀ X₀} {R₀ A₀ : LiftTable α Y₀ X₀} {D : LiftTable α X₀ Y₀}
    {E : LiftTable α Y₀ Y₀} {QF : LiftTable α Y₀ Z₀} {QG : LiftTable α Y₀ T₀}
    {WF : LiftTable α X₀ Z₀} {WG : LiftTable α X₀ T₀}
    (l : (f ⊕ g) ≃ I₀ × Fin 3) (m : J ≃ J₁ × Fin 3)
    (rf : f ≃ F₀ × Fin 3) (rg : g ≃ G₀ × Fin 3)
    {Pplus J₀ Pminus P₁ : chart → Matrix f f ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

include o data in
theorem integrated_native
    (weak : WeakChart U δ)
    (free : FreeCompression P₀ R₀ A₀ D E t₀) (comp : PairErrors V P₀ R₀ U l m t₀ δ)
    (fine : FreeColumn P₀ A₀ QF WF t₀) (coarse : FreeColumn P₀ A₀ QG WG t₀)
    (ef : Admits α (fun u => V.AF u - QF.native U m rf u) (δ*t₀^4))
    (eg : Admits α (fun u => V.AG u - QG.native U m rg u) (δ*t₀^4))
    (ends : FreeEnds P₀ WF WG l rf rg e₀ r)
    (incoming : IncomingData α rp rm sj p Pplus J₀ Pminus P₁)
    (ht : SmallChart t₀ δ) (ha : 0 ≤ α) (he : 0 ≤ e₀)
    (hz : 1 ≤ z) (hk : 1 ≤ K₀) (scale : t₀ = K₀*z^2)
    (hd : 0 ≤ D₀) (fee : e₀ ≤ D₀/z^3) (hw : 0 < w)
    (pay : 3 * max (rp*sj+rm) (max p 1) * (max (rp*sj) rm+p+1) * K₀^5 * (z^2)^8 ≤ w^2)
    (hB : 0 ≤ B₀)
    (price : ∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ *
      ((max (rp*sj+rm) (max p 1)*(D₀+1)+1)/z^3)^(n i) ≤ B₀)
    [Countable I] (mo : MeasuredOwners V1 chart ratio score) (mv : V.Measured)
    (mi : MeasuredInput Pplus J₀ Pminus P₁) (ma : ∀ i, Measurable (fun u => a u i)) :
    ∃ C', Resolves V.projection V.compressed C' ∧ EndBounds α t₀ δ e₀ r V C' ∧
    (∀ u y, Summable (fun i => a u i * V.word C' Pplus J₀ Pminus P₁ (key i) w u y)) ∧
    let f := selectedPayload G1 V1 β ratio score chart
      (fun y u => V.family C' Pplus J₀ Pminus P₁ key w a u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * f y z)) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * f y z‖) ≤ L :=
  integrated_transfer G1 V1 o data key a (free.data l m ha ht.one weak comp)
    (fine.data l m rf free ha ht.one weak ef) (coarse.data l m rg free ha ht.one weak eg)
    ends.particle_bound ends.hole_bound ends.graph incoming ht ha he hz hk scale hd fee hw
    pay hB price mo mv mi ma

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.integrated_native
