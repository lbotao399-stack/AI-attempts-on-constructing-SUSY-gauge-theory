import CommonRing.ChiralMomentum
import XuGap.ActualPresectorChargeMove
import XuGap.ActualGeneratorWeak
import XuGap.ActualSectorsSameRead

/-! Chiral matrix elements before decomposition into sectors. The joint zero
energy projection may have arbitrary multiplicity. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (S : Superalgebra J.resolution.smooth)
    (gen : ∀ j, IsTranslationGenerator J j (S.P j))
local notation "D" => J.resolution.smooth

include gen in
omit [CompleteSpace H] in
theorem ground_kill (v : D) (hv : J.cut 0 v = v) (i : Fin 2) :
    S.Q i v = 0 ∧ S.bar i v = 0 := by
  apply S.vacuum
  apply norm_eq_zero.mp
  exact le_antisymm (((gen 0).cutoff.low 0 le_rfl _ hv).trans (by simp)) (norm_nonneg _)

include gen in
theorem ground_axis (u v : D) (hu : ∀ i, S.Q i u = 0) (hv : ∀ i, S.bar i v = 0)
    (j : Fin 4) (r : ℝ) :
    ⟪(u:H),J.move (r • axis j) v⟫_ℂ = ⟪(u:H),(v:H)⟫_ℂ := by
  let m := innerSL ℂ (u:H)
  let f (t : ℝ) := m (J.move (t • axis j) v)
  have left (i) (z : D) : m (S.bar i z) = 0 := by
    change ⟪u,S.bar i z⟫_ℂ = 0
    rw [← S.adj,hu,inner_zero_left]
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    let w := J.translate (t • axis j) v
    have hw (i) : S.bar i w = 0 := by
      unfold w
      rw [actualPresectorBar_move J S (gen 0).cutoff gen,hv]
      apply Subtype.ext
      exact map_zero _
    have h := chiral_momentum S (m.toLinearMap.comp J.resolution.smooth.subtype) w left hw j
    change m (S.P j w) = 0 at h
    have hz := (m.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (actualGenerator_axis_origin J j (S.P j) (gen j) w)
    change HasDerivAt (fun a : ℝ => m (J.move (a • axis j) w))
        (m (Complex.I • (S.P j w:H))) 0 at hz
    rw [map_smul,h,smul_zero] at hz
    have hs := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hz :
      HasDerivAt (fun a : ℝ => m (J.move (a • axis j) w)) 0 (t-t))
    refine hs.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    change m (J.move (a • axis j) v) = m (J.move ((a-t) • axis j) (J.move (t • axis j) v))
    rw [← ContinuousLinearMap.mul_apply,← J.move_add,← add_smul,sub_add_cancel]
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) r 0
  simpa only [f,zero_smul,J.move_zero,ContinuousLinearMap.one_apply] using he

include gen in
theorem ground_wave (u v : D) (hu : ∀ i, S.Q i u = 0) (hv : ∀ i, S.bar i v = 0)
    (x : FourMomentum) :
    ⟪(u:H),J.U x v⟫_ℂ = ⟪(u:H),(v:H)⟫_ℂ := by
  let z := jointVector x
  have h (a : Finset (Fin 4)) :
      ⟪(u:H),J.move (∑ i ∈ a, z i • axis i) v⟫_ℂ = ⟪(u:H),(v:H)⟫_ℂ := by
    induction a using Finset.induction_on with
    | empty => rw [Finset.sum_empty,J.move_zero,ContinuousLinearMap.one_apply]
    | @insert i a hi ih =>
      rw [Finset.sum_insert hi,J.move_add,ContinuousLinearMap.mul_apply]
      let y := ∑ k ∈ a, z k • axis k
      have hb (k) : S.bar k (J.translate y v) = 0 := by
        rw [actualPresectorBar_move J S (gen 0).cutoff gen,hv]
        apply Subtype.ext
        exact map_zero _
      exact (ground_axis S gen u (J.translate y v) hu hb i (z i)).trans ih
  simpa only [actualPresectorSum_axes] using h Finset.univ

#print axioms XuGap.NativeSchwartz.ground_kill
#print axioms XuGap.NativeSchwartz.ground_axis
#print axioms XuGap.NativeSchwartz.ground_wave
end XuGap.NativeSchwartz
