import SeedAnnulus.Intact

/-! The selector measures the oriented native fine anchors. The stored partition can use another corner of that square. Keep these addresses and their orientation allowances separate. -/
namespace XuGap.SeedAnnulus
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
variable {o : originalFullSeedComponent851 (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 1 ≤ r)
    (inAnn : annulus (sites l V δ fine block) r o x = true)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)
open ActualPhysicalRowPriceBinding851 ActualNativeOwnerFineCount851
  ActualPhysicalRowsBuild851 ActualOwnerEnergyBinding851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)

def base (p : F) := anchor (cell l m (center l) (X.fx p))

structure Registration (A₀ : Config (l*m)) (U : Config m) where
  item : F → Plaquette (l*m)
  face : ∀ p, chord (X.fineGroup p) = TreeSlice.curvature A₀ (item p)
  fine : ∀ p, dist (f p) (base X p) ≤ 1
  corner : ∀ p, base X p ∈ corners l m (item p)
  metric : ∀ p q, X.df p q = faceDist (fineAnchor X) p q
  output : C → Plaquette m
  coarse : ∀ q, dist (g q) (anchor (output q).1) ≤ 2
  value : ∀ q, chord (X.coarseGroup q) = TreeSlice.curvature U (output q)

variable (reg₀ : Registration X f g A₀ U)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include reg₀ in
theorem projected (p q : F) : dist (base X p) (base X q) ≤ X.df p q := by
  rw [reg₀.metric,dist_comm,base,base,AxialCopies.cell_at,AxialCopies.cell_at]
  change (nativeSupDist _ _ : ℝ) ≤ (nativeSupDist (anchor (X.fx q)) (anchor (X.fx p)) : ℝ)
  exact Nat.cast_le.mpr (OccupiedCover.parent_distance (center l)
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne l))))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] in
include reg₀ in
theorem fine_distance (p q : F) :
    dist (f p) (anchor (cell l m (center l) (reg₀.item q).1)) ≤ 3+X.df p q := by
  have h := corner_span (reg₀.item q) _ (reg₀.corner q)
  rw [dist_comm] at h
  exact (dist_triangle _ (base X p) _).trans ((add_le_add (reg₀.fine p)
    ((dist_triangle _ (base X q) _).trans (add_le_add (projected X f g reg₀ p q) h))).trans_eq
      (by ring))

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.base
#print axioms XuGap.SeedAnnulus.Registration
#print axioms XuGap.SeedAnnulus.projected
#print axioms XuGap.SeedAnnulus.fine_distance
