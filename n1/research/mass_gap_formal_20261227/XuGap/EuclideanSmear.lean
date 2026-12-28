import XuGap.EuclideanTranslate

/-!
# Passing from Euclidean words to the physical test-field algebra

First exhaust both smooth inputs, with damping inverted on each band.
Then exhaust the unrestricted orthogonal vector in the Hilbert norm.
The integral uses the given test-field action on the smooth domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H Λ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)

theorem ContinuumSector.euclidean_smooth (i : ι) (z : Momentum)
    {u v : J.resolution.smooth} (hu : (u:H) ∈ Z.euclideanHullᗮ)
    (hv : (v:H) ∈ Z.euclideanHull) : (Z.fields.form i).read z u v = 0 := by
  apply tendsto_nhds_unique
    (J.form_limit tendsto_natCast_atTop_atTop (Z.fields.form i) z u v)
  refine (tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [← J.buffered_cut,← J.buffered_cut]
  exact (Z.euclidean_annihilate i z
    (Z.buffer_stable.buffer_orthogonal.stable_undo Z.euclideanHull.isClosed_orthogonal
      (Nat.cast_nonneg n) _ hu)
    (Z.buffer_stable.stable_undo Z.euclidean_closed (Nat.cast_nonneg n) _ hv)).symm

theorem ContinuumSector.euclidean_smear (i : ι) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) {v : J.resolution.smooth}
    (hv : (v:H) ∈ Z.euclideanHull) :
    ((Z.fields.smear i f).act v : H) ∈ Z.euclideanHull := by
  have he := (Submodule.orthogonal_orthogonal_eq_closure Z.euclideanHull).trans
    Z.euclidean_closed.submodule_topologicalClosure_eq
  rw [← he,Submodule.mem_orthogonal]
  intro u hu
  apply tendsto_nhds_unique ((J.cut_tendsto u).inner tendsto_const_nhds)
  refine (tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall ?_)
  intro n
  have h : ((J.input n).includeBand u : H) ∈ Z.euclideanHullᗮ :=
    (Z.buffer_stable.buffer_orthogonal.closed_cut Z.euclideanHull.isClosed_orthogonal
      (Nat.cast_nonneg n)).2 u hu
  change 0 = ⟪((J.input n).includeBand u : H),((Z.fields.smear i f).act v : H)⟫_ℂ
  rw [Z.fields.sample i f hf]
  simp only [Z.euclidean_smooth i _ h hv,mul_zero,integral_zero]

#print axioms XuGap.ContinuumSector.euclidean_smooth
#print axioms XuGap.ContinuumSector.euclidean_smear

end XuGap
