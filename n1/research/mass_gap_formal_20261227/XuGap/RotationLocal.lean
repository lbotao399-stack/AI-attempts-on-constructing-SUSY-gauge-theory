import XuGap.RotationGrade
import XuGap.VacuumOrbit

/-!
# Pairwise locality for distinct rotation lifts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)

omit [CompleteSpace H] in
theorem CrossLocal.combine {T : SpatialSpectrum H} {r : ℝ} {v w : ι → H}
    (s t : Finset ι) (c d : ι → ℂ)
    (h : ∀ i ∈ s, ∀ k ∈ t, CrossLocal T r (v i) (w i) (v k) (w k)) :
    CrossLocal T r (∑ i ∈ s, c i • v i) (∑ i ∈ s, conj (c i) • w i)
      (∑ k ∈ t, d k • v k) (∑ k ∈ t, conj (d k) • w k) := by
  intro x y hxy
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,Finset.mul_sum]
  rw [Finset.sum_comm (s := t),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i his
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k hkt
  linear_combination conj (c i) * d k * h i his k hkt x y hxy

theorem ContinuumSector.spatial_column (X : ContinuumSector S L ι) (i : ι)
    (f : TimeTest) (x : Spatial) :
    (S.spatialAt 1).U x (X.oddColumn unitScale i f X.fields.vacuum) =
      X.oddAt unitScale i f x X.fields.vacuum := by
  rw [ContinuumSector.oddAt,S.transport_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,JointSpectrum.move,JointSpectrum.move,
    S.fixed_of_ground X.ground]
  simp only [oddPlace,unitScale,inv_one,one_smul,space_split,JointSpectrum.spatialAt]

theorem ContinuumSector.column_pair {i k : ι}
    (hi : X.fields.parity i = true) (hk : X.fields.parity k = true) :
    CrossLocal (S.spatialAt 1) 24
      (X.oddColumn unitScale i u.f X.fields.vacuum)
      (X.oddColumn unitScale (X.fields.conjugate i) u.f X.fields.vacuum)
      (X.oddColumn unitScale k u.f X.fields.vacuum)
      (X.oddColumn unitScale (X.fields.conjugate k) u.f X.fields.vacuum) := by
  intro x y hxy
  simp only [X.spatial_column]
  exact X.odd_far unitScale u hi hk x y hxy _

include hi in
theorem ContinuumSector.turned_pair {R' : Spatial ≃ₗᵢ[ℝ] Spatial} {g' : L}
    (hr : X.action.momentum g = spatialTurn R)
    (hr' : X.action.momentum g' = spatialTurn R') :
    CrossLocal (S.spatialAt 1) 24
      ((X.action.motion g).W (X.oddColumn unitScale i u.f X.fields.vacuum))
      ((X.action.motion g).W (X.oddColumn unitScale (X.fields.conjugate i) u.f X.fields.vacuum))
      ((X.action.motion g').W (X.oddColumn unitScale i u.f X.fields.vacuum))
      ((X.action.motion g').W (X.oddColumn unitScale (X.fields.conjugate i) u.f X.fields.vacuum)) := by
  rw [ContinuumSector.turn_odd hr unitScale u hi,
    ContinuumSector.turn_odd_conjugate hr unitScale u hi,
    ContinuumSector.turn_odd hr' unitScale u hi,
    ContinuumSector.turn_odd_conjugate hr' unitScale u hi]
  exact CrossLocal.combine _ _ (X.mix g i) (X.mix g' i)
    (fun _ hk _ hl => ContinuumSector.column_pair u
      (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2)

#print axioms XuGap.CrossLocal.combine
#print axioms XuGap.ContinuumSector.spatial_column
#print axioms XuGap.ContinuumSector.column_pair
#print axioms XuGap.ContinuumSector.turned_pair

end XuGap
