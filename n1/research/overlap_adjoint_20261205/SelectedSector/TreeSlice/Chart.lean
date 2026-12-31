import TreeSlice.Original

/-! Choose the logarithmic width after the fixed block data, then the band. On all protected links the relative logarithm reconstructs the input and the broad chart cutoff is one. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

open FrozenLog (Profile)
open PatchGap (Plaquette)
open AxialCopies (incident bad)
variable (χ : Profile) {Q : Config m} {t D W r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}

open OccupiedCover (distance_add distance_reverse distance_self)
open PhysicalWindows (liveLinks parents)
variable {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {B M : ℕ} {f : Link (l*m)}

open AxialCopies (Bonds Geometry Squares)
open PatchGap (Bond Label potential)
variable {S T J K I H : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {F C : ℕ} {s : Finset (Bond S T I)} {h : H} {j : Geometry H l m S T J K I}

    {d v c : ℝ}

variable (q : Sector j h s A V Q tree seeds fine block F C R B M t δ D W d v r)

open FrozenLog (square width width_nn ceiling delay)
open HeldChart (logarithm)
variable (cap : ceiling (coefficient l R F C s d v W) ≤ c) (late : t ≤ delay c)

include a q cap late in
theorem chart [Fintype H] (eligible :
    e ∈ liveLinks l m (center l) seeds tree r ∨
    ∃ i ∈ parents (liveLinks l m (center l) seeds tree r) (potential j.read),
      e ∈ potential j.read i) :
    let g := copied l (center l) V e
    let x := logarithm (fundamental (A e*g⁻¹))
    HeldChart.link x * g = A e ∧ square x < (c*t)^2 ∧
      χ.χ (square x/(c*t)^2) = 1 ∧ FrozenLog.relative χ c t (A e) g = x := by
  have y : chord (A e*(copied l (center l) V e)⁻¹) ≤ coefficient l R F C s d v W*t := by
    rcases eligible with h|⟨i,k,f⟩
    · exact active a q h
    exact parent a q k f
  have nn : 0 ≤ coefficient l R F C s d v W := coefficient_nn q.noise.le
  have p := (FrozenLog.larger nn).1.trans_le cap
  have hc := nn.trans_lt p
  have u := y.trans_lt (mul_lt_mul_of_pos_right p q.pos)
  have b := u.le.trans ((FrozenLog.small hc late).2.trans (by linarith [FrozenLog.sheet_pos] :
    FrozenLog.sheet ≤ 2*FrozenLog.sheet))
  have l := (mul_le_mul_of_nonneg_left y
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) width_nn)).trans_lt (by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right ((FrozenLog.larger nn).2.trans_le cap) q.pos)
  have s := (FrozenLog.chord_log b).trans_lt (pow_lt_pow_left₀ l
    (mul_nonneg (mul_nonneg (by norm_num) width_nn) (Real.sqrt_nonneg _)) (by decide : 2 ≠ 0))
  dsimp only
  refine ⟨?_,s,χ.active _ (div_nonneg (FrozenLog.square_nn _) (sq_nonneg _))
    ((div_le_one (sq_pos_of_pos (mul_pos hc q.pos))).mpr s.le),
    FrozenLog.agrees χ hc q.pos late u l⟩
  rw [(FrozenLog.on_sheet b).1,inv_mul_cancel_right]

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.chart
