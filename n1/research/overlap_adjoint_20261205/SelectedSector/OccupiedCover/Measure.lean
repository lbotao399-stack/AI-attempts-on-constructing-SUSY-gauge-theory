import OccupiedCover.HitIntegral
import OccupiedCover.FullPrice

/-! Sign recovery and all prescribed moment and site inequalities concern one and the same integral. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance coverSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
variable {f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f]
    [LinearOrder (SignedSlot g)] {s q h δ W Bp : ℝ}
    {V : Transfer chart f g J} {D : chart → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P₁ : chart → Matrix f f ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {l m b r M : ℕ} [NeZero m] [NeZero l] (origin : Index)
    (root : I → Site (l*m)) (old : I → Finset (Site (l*m))) {η : ℝ}
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : ActualSlots f → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : SignedSlot g → ActualFiniteSU2OverlapU01.Site (l*m)}

def realized {α : ℝ} (b r M : ℕ) (δ η : ℝ) (cut : ℕ)
    (U : chart → ActualFiniteSU2OverlapU01.Config (l*m))
    (X : ActualSlots f → ActualFiniteSU2OverlapU01.Site (l*m))
    (Z : SignedSlot g → ActualFiniteSU2OverlapU01.Site (l*m))
    (L : physicalLayers α s q V D Pplus J₀ Pminus P₁)
    (Jp : ∀ v : labels L.opened L.paired key cut h, Fin (n v.1) → chains (l*m)) : Prop :=
    let G := selectedPayload G1 V1 β ratio score chart
      (fun y u => V.family D Pplus J₀ Pminus P₁ key h a u y)
    let F := fun v : labels L.opened L.paired key cut h => selectedPayload G1 V1 β ratio score chart
      (item L.opened L.paired key cut a v)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    recorded L.opened L.paired key cut U X Z r h 1 Jp ∧
    Countable (labels L.opened L.paired key cut h) ∧
    (∀ v y, Integrable (fun u => ρ u * F v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * F v y u) (∫ u, ρ u * G y u)) ∧
    ∀ (j : ℕ) (z : Site m),
    (∑' v, ∑ y, ∫⁻ u, ENNReal.ofReal
      (multiplier L.opened L.paired key cut old origin b M j z δ X r Jp v * ‖ρ u * F v y u‖)) ≤
      integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * hitCost l b M j δ η)

include o data in
theorem realize_integral {α : ℝ} (cut : ℕ) (L : physicalLayers α (s/W^3) q V D Pplus J₀ Pminus P₁)
    (ha : 0 ≤ α) (hc : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (p : L.paired.cap (Bp*W^2)) (hη : 0 ≤ η)
    [Countable I] (mo : MeasuredOwners V1 chart ratio score)
    (op : pathMeasurable L.opened) (pc : pathMeasurable L.paired)
    (ma : ∀ i, Measurable (fun u => a u i))
    (large : 2*δ*(tileCount M:ℝ) ≤ l) (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    (pay : anchorPay root old a r (widthCost s q 1 Bp/W^3) η n)
    (Jp : ∀ v : labels L.opened L.paired key cut h, Fin (n v.1) → chains (l*m))
    (rec : recorded L.opened L.paired key cut U X Z r h 1 Jp) :
    realized (β := β) (Q := Q) (ratio := ratio) (score := score)
      (Kc := Kc) (Dc := Dc) (ac := ac) (R := R) (S := S) (k := k)
      (e := e) (x := x) (c := c) (t := t)
      G1 V1 key a origin old b r M δ η cut U X Z L Jp := by
  have count : Countable (labels L.opened L.paired key cut h) :=
    indices_countable _ _ _ _ ha ((pow_pos pr 3).trans_le cap) zero_le_one
      (div_nonneg hs (pow_nonneg pr.le _)) L.op p L.sq
  have hp := full_price root old a (width_nn pr hs hb q) pay
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Site (l*m)))) hη
  obtain ⟨_,hi,eq⟩ := integrated_items G1 V1 o data key a cut L ha zero_le_one pr cap hs hb cl
    p hpos hp mo op pc ma
  exact ⟨rec,count,hi,eq,hit_integral G1 V1 o data key a origin root old cut L ha hc pr cap hs
    hb cl p hη mo op pc ma large pos fine base occ pay Jp rec⟩

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.realized
#print axioms XuGap.OccupiedCover.realize_integral
