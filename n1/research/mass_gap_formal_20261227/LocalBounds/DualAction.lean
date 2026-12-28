import LocalBounds.Momenta
import LocalBounds.Space

/-!
# From the action on test directions to the action on spectral projections

The spatial entries are covector components. Translation covariance on
the Hilbert space determines the projection covariance by uniqueness
of the scalar characteristic functions in Spectral.Model.covariance.
-/
noncomputable section
open Filter Topology MeasureTheory Set Classical
open scoped InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 165000

theorem Compose.split_four (p : Four) : Spectral.split (merge p) = p :=
  Prod.ext (split_merge p).1 (split_merge p).2

theorem Compose.spacetime_sum (v : D2.V) : ∑ i, v i • Hook.e i = v := by
  ext j
  simp [Hook.e,Pi.single_apply,Finset.sum_apply]

theorem Compose.coordinates_freq (y v : D2.V) :
    nullFreq (Spectral.split y) v = ∑ i, y i * v i := by
  change y 0 * v 0 + ⟪Hook.spatial v,Hook.spatial y⟫_ℝ = _
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  rfl

theorem Compose.freq_injective : Function.Injective nullFreq := by
  intro p q h
  have u : merge p = merge q := by
    funext i
    have t := DFunLike.congr_fun h (Hook.e i)
    have f (x : Four) : nullFreq x (Hook.e i) = merge x i := by
      have a := coordinates_freq (merge x) (Hook.e i)
      rw [split_four] at a
      simpa [Hook.e,Pi.single_apply] using a
    simpa only [f] using t
  simpa only [split_four] using congrArg Spectral.split u

def Compose.dualAction (R : D2.V ≃L[ℝ] D2.V) (p : Four) : Four :=
  Spectral.split (fun i => nullFreq p (R (Hook.e i)))

theorem Compose.dual_action_value (R : D2.V ≃L[ℝ] D2.V) (p : Four) (v : D2.V) :
    nullFreq (dualAction R p) v = nullFreq p (R v) := by
  unfold dualAction
  rw [coordinates_freq]
  conv_rhs => rw [← spacetime_sum v]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem Compose.dual_action_injective (R : D2.V ≃L[ℝ] D2.V) : Function.Injective (dualAction R) := by
  intro p q h
  apply freq_injective
  apply LinearMap.ext
  intro v
  simpa only [dual_action_value,ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (fun l => nullFreq l (R.symm v)) h

theorem Compose.dual_action_continuous (R : D2.V ≃L[ℝ] D2.V) : Continuous (dualAction R) := by
  apply Spectral.split.continuous.comp
  apply continuous_pi
  intro i
  let x := Spectral.split (R (Hook.e i))
  exact (continuous_fst.mul (continuous_const (y := x.1))).add
    ((continuous_const (y := x.2)).inner continuous_snd)

variable {H X Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}

/-- The argument of Motion.U has the opposite sign to that of Model.T.
The minus sign occurs on both sides of the intertwining identity. -/
theorem Compose.projection_transform (action : ∀ x, m.U x = S.U (-x))
    (R : D2.V ≃L[ℝ] D2.V) (T : H ≃ₗᵢ[ℂ] H)
    (cov : ∀ x v, m.U x (T v) = T (m.U (R x) v))
    {A : Set Four} (ha : MeasurableSet A) (v : H) :
    T (S.proj (dualAction R ⁻¹' A) v) = S.proj A (T v) := by
  refine (S.covariance T (dualAction R) (fun x => Spectral.split (R (merge x)))
    (dual_action_continuous R).measurable ?_ ?_ ha v).symm
  · intro p x
    have h := dual_action_value R p (merge x)
    change Spectral.pair _ (Spectral.split (merge x)) = _ at h
    rw [split_four] at h
    exact h
  · intro x w
    have h := cov (-merge x) w
    rw [map_neg,action,action,neg_neg,neg_neg,Model.U,Model.U,split_four] at h
    exact h

theorem Compose.image_step {k : Z → Four} {t : Z → Z} (onto : Function.Surjective t)
    (R : D2.V ≃L[ℝ] D2.V) (dual : ∀ z v, nullFreq (k (t z)) v = nullFreq (k z) (R v))
    (K : Set Z) : dualAction R ⁻¹' (k '' K) = k '' (t ⁻¹' K) := by
  have h (z : Z) : dualAction R (k z) = k (t z) := by
    apply freq_injective
    apply LinearMap.ext
    intro v
    rw [dual_action_value,dual]
  ext p
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨y,rfl⟩ := onto z
    exact ⟨y,hz,dual_action_injective R ((h y).trans he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨t z,hz,(h z).symm⟩

#print axioms XuGap.Compose.split_four
#print axioms XuGap.Compose.spacetime_sum
#print axioms XuGap.Compose.coordinates_freq
#print axioms XuGap.Compose.freq_injective
#print axioms XuGap.Compose.dual_action_value
#print axioms XuGap.Compose.dual_action_injective
#print axioms XuGap.Compose.dual_action_continuous
#print axioms XuGap.Compose.projection_transform
#print axioms XuGap.Compose.image_step
end XuGap
