import PhysicalComparison.Fine

/-! Each boundary occurrence charges one physical noise reading at distance at most five. The sum over registered rows keeps a safe factor of four when labels coincide. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 NativeSchwartz
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open AxialCopies (cell center)
open ActualRepairCompatiblePair851 (fineCenter)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := SeedBudget.torus m
open ActualPhysicalRowPriceBinding851 (Input)
open SeedReserves (rf rn rc)
variable {F B C K : Type} [Fintype F] [Fintype B]
    (X : Input (n := l*m) (m := m) (F := F) (B := B) (C := C) (K := K))
    (f : F → ActualNativeFaceSelectorBall851.Site m)
    (g : C → ActualNativeFaceSelectorBall851.Site m)
    (b : B → ActualNativeFaceSelectorBall851.Site m)
    {U : Config (l*m)} {V Q : Config m}
    (labels : SeedEnergy.Roster X f g b U V Q)

omit [Fintype F] in
theorem one_noise (c : C) (e : Link m) (J : ℕ)
    (hd : dist (anchor (labels.labels.output c).1) (anchor e.1) ≤ 1) :
    TreeSlice.noise V Q e ≤ ∑ j, window (J+10) 1 (g c) (b j) * rn X j := by
  let j := Function.surjInv labels.bonds e
  have he : labels.bond j = e := Function.surjInv_eq labels.bonds e
  have d := labels.position j
  rw [he,dist_comm] at d
  have t : dist (g c) (b j) ≤ ((J+10:ℕ):ℝ) := by
    refine (dist_triangle _ _ _).trans ((add_le_add (labels.labels.coarse c)
      ((dist_triangle _ _ _).trans (add_le_add hd d))).trans ?_)
    push_cast
    linarith
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f:=fun k =>
    window (J+10) 1 (g c) (b k) * rn X k)
    (fun _ _ => mul_nonneg (window_nn zero_le_one _ _ _) (Real.sqrt_nonneg _)) (Finset.mem_univ j))
  rw [window,if_pos t,one_mul,rn,labels.noise,he]

omit [Fintype F] in
theorem noise (c : C) (J : ℕ) :
    FrameComparison.boundary (TreeSlice.noise V Q) (labels.labels.output c).1
      (labels.labels.output c).2.1.1 (labels.labels.output c).2.1.2 ≤
    ∑ k, window (J+10) 4 (g c) (b k) * rn X k := by
  let y := (labels.labels.output c).1
  let i := (labels.labels.output c).2.1.1
  let j := (labels.labels.output c).2.1.2
  have h := one_noise X f g b labels c
  have h0 : dist (anchor y) (anchor y) ≤ 1 := by simp
  refine (add_le_add (add_le_add (h (y,i) J h0)
    (h (advance y i,j) J (SeedEnergy.edge y i)))
    (add_le_add (h (y,j) J h0)
    (h (advance y j,i) J (SeedEnergy.edge y j)))).trans (le_of_eq ?_)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold window
  split <;> ring

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.one_noise
#print axioms XuGap.PhysicalComparison.noise
