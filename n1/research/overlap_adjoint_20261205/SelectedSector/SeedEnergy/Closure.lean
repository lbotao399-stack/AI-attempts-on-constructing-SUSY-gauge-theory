import SeedEnergy.Witnesses

/-! Every strong input inspected from an inner row is listed. The H300 profile tests and the 20r graph give the actual assignment without a separate closure hypothesis. -/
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

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include hr sector h ht pos hD in
theorem assign_fine (hx : M x = true) (i : F) (hd : dist x (SeedAnnulus.base X i) ≤ 2*r)
    (hv : X.t < SeedReserves.rf X i) : i ∈ rawOwned M f := by
  have hm : h.labels.item i ∈ fine := by
    by_contra hn
    have w := sector.upper _ hn (observed hr hx hd _ (h.labels.corner i))
    rw [SeedReserves.rf,h.labels.face] at hv
    rw [ht] at w
    linarith only [w,hv,mul_le_mul_of_nonneg_right hD pos.le]
  let j : Seeds l V δ fine block := .inl ⟨_,hm⟩
  have hy : SeedAnnulus.base X i ∈ S j := h.labels.corner i
  exact place f i (join hr hx hy hd) hy ((h.labels.fine i).trans (by linarith))

omit [Fintype F] [Fintype C] [Fintype K] [DecidableEq C] in
include hr sector h ht in
theorem assign_noise (hx : M x = true) (i : B) (hd : dist x (anchor (h.bond i).1) ≤ 2*r)
    (hv : 2*(W*X.t) < SeedReserves.rn X i) : i ∈ rawOwned M b := by
  have hm : h.bond i ∈ block := by
    by_contra hn
    have w := sector.quiet _ hn (observed hr hx hd _ (Finset.mem_insert_self _ _))
    rw [SeedReserves.rn,h.noise] at hv
    rw [ht] at w
    exact hv.not_ge w.le
  let j : Seeds l V δ fine block := .inr (.inl ⟨_,hm⟩)
  have hy : anchor (h.bond i).1 ∈ S j := Finset.mem_insert_self _ _
  exact place b i (join hr hx hy hd) hy ((h.position i).trans (by linarith))

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include hr sector h ht pos hD in
theorem closed : SeedReserves.Closed X (rawOwned M f) r := by
  intro i hi j hd hv
  refine assign_fine hr sector X f g b h ht hD pos (x := f i)
    (Finset.mem_filter.mp hi).2 j ?_ hv
  have e := SeedAnnulus.projected X f g h.labels i j
  exact (dist_triangle _ _ _).trans
    ((add_le_add (h.labels.fine i) (e.trans hd)).trans (by linarith))

omit [Fintype K] [DecidableEq C] in
include hr sector h ht pos hD in
theorem holds : SeedAffected.Holds X (rawOwned M f) (rawOwned M b) (rawOwned M g) f b g r W := by
  constructor
  · intro q hq i hd hv
    refine assign_fine hr sector X f g b h ht hD pos (x := g q)
      (Finset.mem_filter.mp hq).2 i ?_ hv
    exact (dist_triangle _ _ _).trans ((add_le_add hd (h.labels.fine i)).trans (by linarith))
  intro q hq i hd hv
  refine assign_noise hr sector X f g b h ht (x := g q) (Finset.mem_filter.mp hq).2 i ?_ hv
  exact (dist_triangle _ _ _).trans ((add_le_add hd (h.position i)).trans (by linarith))

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.assign_fine
#print axioms XuGap.SeedEnergy.assign_noise
#print axioms XuGap.SeedEnergy.closed
#print axioms XuGap.SeedEnergy.holds
