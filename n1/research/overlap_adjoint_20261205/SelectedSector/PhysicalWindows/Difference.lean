import PhysicalWindows.Mixture

/-! Resolve the discrepancy on the finite neighborhood, without changing the affine offsets or discarding any extra positive channel. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}

theorem decomposition (hc : colors W.active) (h : entries Q)
    (outside : ∀ z ∈ W.active, ¬ near R x z → component Z x Q z = combine V a R x w z)
    (u : Coordinate n → ℝ) :
    Q (slice W.active (turn Z x.1 u) x.2) =
      (∑ j ∈ neighborhood R a x, w j * selectedLinearValue W V j u) +
      ∑ z ∈ neighborhood R id x, defect W V a R Z x Q w z * project W.active u z := by
  rw [expansion Z hc h,← combined_row]
  have he : ∑ z ∈ neighborhood R id x, defect W V a R Z x Q w z * project W.active u z =
      ∑ z, defect W V a R Z x Q w z * project W.active u z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    by_cases g : z ∈ W.active
    · simp only [defect,if_pos g,outside z g (fun hn => hz (in_neighborhood.mpr hn)),
        sub_self,zero_mul]
    simp only [defect,if_neg g,zero_mul]
  rw [he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases g : z ∈ W.active
  · rw [defect,if_pos g,sub_mul,add_sub_cancel]
  simp only [project,if_neg g,mul_zero,add_zero]

theorem local_count : (neighborhood R id x).card ≤ multiplicity R := by
  apply count_ball x
  intro z hz
  have k : near R x z := in_neighborhood.mp hz
  unfold near
  rw [OccupiedCover.distance_symm]
  exact k

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.decomposition
#print axioms XuGap.PhysicalWindows.local_count
