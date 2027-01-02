import SeedEnergy.Flags

/-! The current physical rows cover the stored plaquettes and bonds. Output flags are inspected at the same strict coarse threshold. -/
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

structure Roster (A₀ : Config (l*m)) (U Q : Config m) where
  labels : SeedAnnulus.Registration X f g A₀ U
  bond : B → Link m
  noise : ∀ j, chord (X.noiseGroup j) = TreeSlice.noise U Q (bond j)
  position : ∀ j, dist (b j) (anchor (bond j).1) ≤ 2
  inputs : Function.Surjective labels.item
  outputs : Function.Surjective labels.output
  bonds : Function.Surjective bond

variable (h : Roster X f g b A₀ U Q)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include hr h in
theorem flag_witness (hx : x ∈ bad U X.tc) :
    ∃ q, X.tc < SeedReserves.rc X q ∧ x ∈ flags (h.labels.output q) ∧ dist (g q) x ≤ 2*r := by
  obtain ⟨p,hp,hx⟩ := flag hx
  obtain ⟨q,rfl⟩ := h.outputs p
  refine ⟨q,by rw [SeedReserves.rc,h.labels.value]; exact hp,hx,?_⟩
  exact (dist_triangle _ _ _).trans
    ((add_le_add (h.labels.coarse q) (close _ hx)).trans (by linarith))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include hr h sector in
theorem fine_witness (i : ↥fine) :
    ∃ p, D*t ≤ SeedReserves.rf X p ∧ h.labels.item p = i.val ∧
      ∃ y ∈ corners l m i.val, dist (f p) y ≤ 2*r := by
  obtain ⟨p,hp⟩ := h.inputs i.val
  refine ⟨p,?_,hp,?_⟩
  · rw [SeedReserves.rf,h.labels.face,hp]
    exact (sector.lower _ i.property).le
  rw [← hp]
  exact ⟨_,h.labels.corner p,(h.labels.fine p).trans (by linarith)⟩

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include hr h sector in
theorem noise_witness (i : ↥block) :
    ∃ j, W*t ≤ SeedReserves.rn X j ∧ h.bond j = i.val ∧
      ∃ y ∈ locations (.inr i.val), dist (b j) y ≤ 2*r := by
  obtain ⟨j,hj⟩ := h.bonds i.val
  refine ⟨j,?_,hj,?_⟩
  · rw [SeedReserves.rn,h.noise,hj]
    exact (sector.loud _ i.property).le
  rw [← hj]
  exact ⟨_,Finset.mem_insert_self _ _,(h.position j).trans (by linarith)⟩

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.Roster
#print axioms XuGap.SeedEnergy.flag_witness
#print axioms XuGap.SeedEnergy.fine_witness
#print axioms XuGap.SeedEnergy.noise_witness
