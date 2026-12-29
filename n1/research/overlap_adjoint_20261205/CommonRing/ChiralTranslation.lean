import CommonRing.ChiralMomentum
import XuGap.TensorDistance
import XuGap.CenteredReading

/-! Use the true translation generators and only the common smooth domain. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {H L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group L] [TopologicalSpace L] {S : JointSpectrum H} (Z : ContinuumSector S L ι)
    (m : H →L[ℂ] ℂ) (left : ∀ i w, m (Z.fields.susy.bar i w) = 0)
    (v : S.resolution.smooth) (right : ∀ i, Z.fields.susy.bar i v = 0)

include left right in
theorem chiral_axis (j : Fin 4) (r : ℝ) :
    m (S.move (r • axis j) v) = m v := by
  let f (t : ℝ) := m (S.move (t • axis j) v)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    let w := S.translate (t • axis j) v
    have hw (i) : Z.fields.susy.bar i w = 0 := by
      unfold w
      rw [Z.chargeAdj,right]
      apply Subtype.ext
      exact map_zero _
    have h := chiral_momentum Z.fields.susy (m.toLinearMap.comp S.resolution.smooth.subtype)
      w left hw j
    change m (Z.fields.susy.P j (S.translate (t • axis j) v)) = 0 at h
    rw [Z.momentum_shift] at h
    change m (S.move (t • axis j) (Z.fields.susy.P j v)) = 0 at h
    have hy := (m.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (Z.move_slope j v t)
    change HasDerivAt f (m (Complex.I • S.move (t • axis j) (Z.fields.susy.P j v))) t at hy
    rwa [map_smul,h,smul_zero] at hy
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) r 0
  simpa only [f,zero_smul,S.move_zero,ContinuousLinearMap.one_apply] using h

include left right in
theorem chiral_translation (x : Momentum) :
    m (S.move x v) = m v := by
  have h (a : Finset (Fin 4)) : m (S.move (∑ i ∈ a, x i • axis i) v) = m v := by
    induction a using Finset.induction_on with
    | empty => rw [Finset.sum_empty,S.move_zero,ContinuousLinearMap.one_apply]
    | @insert i a hi ih =>
      rw [Finset.sum_insert hi,S.move_add,ContinuousLinearMap.mul_apply]
      let y := ∑ k ∈ a, x k • axis k
      have hright (k) : Z.fields.susy.bar k (S.translate y v) = 0 := by
        rw [Z.chargeAdj,right]
        apply Subtype.ext
        exact map_zero _
      exact (chiral_axis Z m left (S.translate y v) hright i (x i)).trans ih
  simpa only [sum_axes] using h Finset.univ

#print axioms XuGap.NativeSchwartz.chiral_axis
#print axioms XuGap.NativeSchwartz.chiral_translation
end XuGap.NativeSchwartz
