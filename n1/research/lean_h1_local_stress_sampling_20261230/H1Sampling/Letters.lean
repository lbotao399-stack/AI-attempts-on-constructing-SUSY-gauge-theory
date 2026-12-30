import H1Sampling.Densities
import D4Bridge.PointLabels
import D4Bridge.WordMatrix
import XuGap.TensorBasis

/-! The alphabet uses the original point chart and both grades. Its
cardinality is controlled by the spin copy index. -/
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

abbrev SampleLetter (K : TensorBasis V) := Bool × K.L.indices × ℕ × ℕ

def sampleWord (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum) :
    List (SampleLetter K) → J.resolution.smooth
  | [] => Z.fields.vacuum
  | (p,k,i,n) :: w =>
      (Z.fields.smear (C.label p (K.basis k)) (localSample (z i) n)).act (sampleWord C K z w)

theorem countable_words (K : TensorBasis V) [Countable K.L.copy] :
    Countable (List (SampleLetter K)) := by
  unfold SampleLetter SpinLayout.indices SpinLayout.places
  infer_instance

theorem basis_read_zero (K : TensorBasis V) (cover : pointLabels C)
    {W : Type} [AddCommGroup W] [Module ℂ W] (L : Module.End ℂ J.resolution.smooth →ₗ[ℂ] W)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g)
    (h : ∀ p k, L (Z.fields.smear (C.label p (K.basis k)) g).act = 0) (a : ι) :
    L (Z.fields.smear a g).act = 0 := by
  have hz (p : Bool) : L.comp (C.readTest p g) = 0 := by
    apply K.basis.ext
    intro k
    have e : C.readTest p g (K.basis k) = (Z.fields.smear (C.label p (K.basis k)) g).act :=
      C.sample g hg p (K.basis k)
    rw [LinearMap.comp_apply,LinearMap.zero_apply,e,h]
  obtain ⟨v,hv⟩ := cover a
  rw [origin_label hv hg,map_add,← LinearMap.comp_apply,← LinearMap.comp_apply L (C.readTest true g),
    hz,hz,LinearMap.zero_apply,zero_add]

def matrixRead {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (u v : H') : Module.End ℂ H' →ₗ[ℂ] ℂ where
  toFun T := ⟪u,T v⟫_ℂ
  map_add' X Y := by rw [LinearMap.add_apply,inner_add_right]
  map_smul' c X := by rw [LinearMap.smul_apply,inner_smul_right]; rfl

theorem letter_zero {z : ℕ → Momentum} (hz : DenseRange z) (a : ι)
    (u v : J.resolution.smooth)
    (h : ∀ i n, ⟪u,(Z.fields.smear a (localSample (z i) n)).act v⟫_ℂ = 0)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) :
    ⟪u,(Z.fields.smear a g).act v⟫_ℂ = 0 := by
  let f := fun x => (Z.fields.form a).read x u v
  have hf : Continuous f := (Z.fields.form a).continuous u v
  have center (i : ℕ) : f (z i) = 0 := by
    refine tendsto_nhds_unique (localSample_limit (z i) hf) (tendsto_const_nhds.congr' ?_)
    filter_upwards with n
    rw [← Z.fields.sample a _ (localSample_compact _ _) u v]
    exact (h i n).symm
  have allzero : f = 0 := by
    funext x
    exact dense_cone_test hz hf (s := coneSize x + 1) (fun i _ => center i) x (by linarith)
  have sample : ⟪u,(Z.fields.smear a g).act v⟫_ℂ = ∫ x, g x * f x :=
    Z.fields.sample a g hg u v
  rw [sample,allzero]
  simp

#print axioms XuGap.NativeSchwartz.SampleLetter
#print axioms XuGap.NativeSchwartz.sampleWord
#print axioms XuGap.NativeSchwartz.countable_words
#print axioms XuGap.NativeSchwartz.basis_read_zero
#print axioms XuGap.NativeSchwartz.matrixRead
#print axioms XuGap.NativeSchwartz.letter_zero

end XuGap.NativeSchwartz
