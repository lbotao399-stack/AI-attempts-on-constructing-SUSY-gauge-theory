import XuGap.BufferBound

/-!
# Euclidean time maps the Hilbert space into the common smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

def JointSpectrum.buffered : H →ₗ[ℂ] S.resolution.smooth :=
  S.buffer.toLinearMap.codRestrict _ fun v m =>
    ⟨(Real.exp 1 * m.factorial) * ‖v‖,fun j => S.buffer_bound m j v⟩

theorem JointSpectrum.buffered_cut (e : ℝ) (u : H) :
    S.buffered (S.read (undoBuffer e) u) = (S.input e).includeBand u := by
  apply Subtype.ext
  exact DFunLike.congr_fun (S.buffer_undo e) u

theorem JointSpectrum.buffered_cost (m : ℕ) (v : H) :
    S.resolution.pieces.p m (S.buffered v) ≤ Real.exp 1 * m.factorial * ‖v‖ :=
  S.resolution.pieces.least (fun j => S.buffer_bound m j v)

theorem JointSpectrum.buffered_limit (m : ℕ) {x : ℕ → H} {v : H} (h : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => S.resolution.pieces.p m (S.buffered (x n)-S.buffered v))
      atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  have b := h.const_mul (Real.exp 1 * m.factorial)
  rw [mul_zero] at b
  apply squeeze_zero (fun _ => apply_nonneg _ _) _ b
  intro n
  rw [← map_sub]
  exact S.buffered_cost m _

theorem JointSpectrum.buffered_form (F : PointForm S.resolution.pieces) (z : Momentum)
    {x y : ℕ → H} {u v : H} (h : Tendsto x atTop (𝓝 u)) (g : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun n => F.read z (S.buffered (x n)) (S.buffered (y n))) atTop
      (𝓝 (F.read z (S.buffered u) (S.buffered v))) := by
  obtain ⟨δ,ht,b⟩ := F.approximate (S.buffered_limit _ h) (S.buffered_limit _ g)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => b n z) ht

#print axioms XuGap.JointSpectrum.buffered_cut
#print axioms XuGap.JointSpectrum.buffered_cost
#print axioms XuGap.JointSpectrum.buffered_limit
#print axioms XuGap.JointSpectrum.buffered_form

end XuGap
