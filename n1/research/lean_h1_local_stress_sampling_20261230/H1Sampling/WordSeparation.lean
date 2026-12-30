import H1Sampling.Letters

/-! Separation on the smooth domain. To pass from sampled letters to
arbitrary compact insertions, peel off the leftmost operation using its
common-domain adjoint. Only one continuous point form is used at a time. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {K : TensorBasis V} {z : ℕ → Momentum}
    (hz : DenseRange z) (cover : pointLabels C)

include hz cover in
theorem append_letter {u : J.resolution.smooth}
    (h : ∀ w, ⟪sampleWord C K z w,u⟫_ℂ = 0)
    (A : Z.fields.fields univ) (w : List (SampleLetter K)) :
    ⟪sampleWord C K z w,A.val.back u⟫_ℂ = 0 := by
  have adj : CoreAdjoint A.val.act A.val.back := A.val.formal
  rw [← adj,← inner_conj_symm]
  suffices ⟪u,A.val.act (sampleWord C K z w)⟫_ℂ = 0 by rw [this,map_zero]
  obtain ⟨a,g,hg,_,ha⟩ := A.property
  rw [ha]
  apply basis_read_zero K cover (matrixRead u (sampleWord C K z w)) hg _ a
  intro p k
  apply letter_zero hz (C.label p (K.basis k)) u (sampleWord C K z w) _ hg
  intro i n
  rw [← inner_conj_symm]
  rw [show ⟪(Z.fields.smear (C.label p (K.basis k)) (localSample (z i) n)).act
    (sampleWord C K z w),u⟫_ℂ = 0 from h ((p,k,i,n) :: w),map_zero]

include hz cover in
theorem separate_smooth {u : J.resolution.smooth}
    (h : ∀ w, ⟪sampleWord C K z w,u⟫_ℂ = 0) : u = 0 := by
  have allwords (v : List (Z.fields.fields univ)) : ⟪Z.fields.word v,u⟫_ℂ = 0 := by
    induction v generalizing u with
    | nil => exact h []
    | cons A v ih =>
      have adj : CoreAdjoint A.val.act A.val.back := A.val.formal
      rw [ContinuumFields.word,adj]
      exact ih (append_letter hz cover h A)
  apply Subtype.ext
  change (u:H) = (0:H)
  apply matrix_detects Z.fields Z.cyclic
  intro w
  rw [inner_zero_right]
  exact allwords w

include hz cover in
theorem separate_action {A D : Module.End ℂ J.resolution.smooth} (ha : CoreAdjoint A D)
    (h : ∀ u v, ⟪sampleWord C K z u,A (sampleWord C K z v)⟫_ℂ = 0) : A = 0 := by
  have ket (v) : A (sampleWord C K z v) = 0 :=
    separate_smooth hz cover (fun w => h w v)
  have back (y) : D y = 0 := by
    apply separate_smooth (K := K) hz cover
    intro v
    rw [← ha,ket,inner_zero_left]
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ha,back,LinearMap.zero_apply,inner_zero_right,inner_zero_left]

#print axioms XuGap.NativeSchwartz.append_letter
#print axioms XuGap.NativeSchwartz.separate_smooth
#print axioms XuGap.NativeSchwartz.separate_action

end XuGap.NativeSchwartz
