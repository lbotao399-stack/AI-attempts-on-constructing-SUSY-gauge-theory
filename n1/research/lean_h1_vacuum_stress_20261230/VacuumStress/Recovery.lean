import VacuumStress.Column

/-! Recover all compactly supported readings from the vacuum alone. The energy cutoff is sent to infinity only after recovering a fixed local probe. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable {U : SpinStress V} {K : TensorBasis V} {z : ℕ → Momentum}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)
    (cover : pointLabels C) (hz : DenseRange z)

omit [MeasurableSpace Λ] in
theorem cut_pairings (h : cutTests C U K z)
    (p : Bool) (k : K.L.indices) (j : HookIdx) (m : ℕ) (u : H) :
    readsAt C U z (C.label p (K.basis k)) j
      ⟨J.cut m u,J.cut_smooth m u⟩ Z.fields.vacuum := by
  intro i ε hε N
  have hp : 0 < ‖u‖ + 1 := by positivity
  obtain ⟨n,hn,hn'⟩ := h p k j i m (ε / (‖u‖ + 1)) (div_pos hε hp) N
  refine ⟨n,hn,?_⟩
  dsimp only
  rw [cut_read]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  have h' := (lt_div_iff₀' hp).mp hn'
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) h'

include P he hd hz in
theorem recover_column (h : cutTests C U K z)
    (p : Bool) (k : K.L.indices) (j : HookIdx) {g : SpaceTest} (hg : HasCompactSupport ⇑g)
    {r t : ℝ} (hk : tsupport g ⊆ localCone r) (hr : r < t) (ht : 1 ≤ t) :
    columnError C U (C.label p (K.basis k)) g j t = 0 := by
  let x := columnError C U (C.label p (K.basis k)) g j t
  have hc (m : ℕ) : J.cut m x = 0 := by
    apply ext_inner_left ℂ
    intro u
    have q := recover_read P he hd hz (cut_pairings h p k j m u) hg hk hr ht
    rw [cut_read] at q
    rw [inner_zero_right]
    exact q
  exact tendsto_nhds_unique (J.cut_tendsto x)
    (tendsto_const_nhds.congr (fun m => (hc m).symm))

include P he hd cover hz in
theorem exact_local (h : cutTests C U K z) (a : ι) {g : SpaceTest}
    (hg : HasCompactSupport ⇑g) {r t : ℝ}
    (hk : tsupport g ⊆ localCone r) (hr : r < t) (ht : 1 ≤ t) (j : HookIdx) :
    C.measuredStress U a g j t = probeWord (Z.fields.smear a g).act (Z.fields.raisedP j) := by
  let D := wallError C U j t
  let L : Module.End ℂ (Module.End ℂ J.resolution.smooth) :=
    Complex.I • (LinearMap.mulLeft ℂ D - LinearMap.mulRight ℂ D)
  rw [MultipletChart.measuredStress,← sub_eq_zero,← map_sub]
  change L (Z.fields.smear a g).act = 0
  apply basis_read_zero K cover L hg _ a
  intro p k
  exact (vacuum_suffices C U p (K.basis k) hg j ht).mp
    (recover_column P he hd hz h p k j hg hk hr ht)

#print axioms XuGap.VacuumStress.cut_pairings
#print axioms XuGap.VacuumStress.recover_column
#print axioms XuGap.VacuumStress.exact_local

end XuGap.VacuumStress
