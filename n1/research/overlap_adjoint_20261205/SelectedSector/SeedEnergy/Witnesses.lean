import SeedEnergy.Roster

/-! A witness of the actual chosen seed carries its full typed name. At most four distinct output sites are allocated to each coarse plaquette. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (nativeSupDist faceDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V U Q : Config m} {δ r t D W c : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)} {A₀ : Config (l*m)}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualInnerOwnerRefinement851 ActualOwnerEnergyBinding851
variable {o : ActualInnerComponent (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 3 ≤ r)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
open ActualPhysicalRowPriceBinding851 ActualNativeOwnerFineCount851
  ActualPhysicalRowsBuild851 ActualOwnerEnergyBinding851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
variable (b : B → ActualNativeFaceSelectorBall851.Site m)
variable (h : Roster X f g b A₀ U Q) (ht : t = X.t)
    (onFlags : bad V δ ⊆ bad U X.tc) (hD : 2*D ≤ 1) (pos : 0 < X.t)
local notation "S" => sites l V δ fine block
local notation "M" => actualInnerMask (sites l V δ fine block) r o

def witnesses (hr : 3 ≤ r) (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
    (h : Roster X f g b A₀ U Q) (ht : t = X.t) (onFlags : bad V δ ⊆ bad U X.tc) :
    SeedReserves.Witnesses X (rawOwned M f) (rawOwned M b) (rawOwned M g)
      (actualInnerSeeds S r o) (Plaquette (l*m)) (Link m) (ActualNativeFaceSelectorBall851.Site m)
      D W where
  name := name
  label := named.injOn
  fine := h.labels.item
  bond := h.bond
  flag := fun q => flags (h.labels.output q)
  corners := fun q => four _
  paid := by
    classical
    intro i hi
    have hj : actualInnerOwner S r i = o := (Finset.mem_filter.mp hi).2
    rcases i with p | j | y
    · obtain ⟨q,hq,he,z,hz,hd⟩ := fine_witness hr sector X f g b h p
      exact Or.inl ⟨q,place f q hj hz hd,ht ▸ hq,by simp [name,he]⟩
    · obtain ⟨q,hq,he,z,hz,hd⟩ := noise_witness hr sector X f g b h j
      exact Or.inr (Or.inl ⟨q,place b q hj hz hd,ht ▸ hq,by simp [name,he]⟩)
    obtain ⟨q,hq,he,hd⟩ := flag_witness hr X f g b h (onFlags y.property)
    exact Or.inr (Or.inr ⟨q,place g q hj (Finset.mem_singleton_self _) hd,hq,y.val,he,rfl⟩)

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.witnesses
