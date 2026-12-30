import H1Sampling.Recovery
import H1Sampling.OnePhase

/-! The diagonal test can be checked at different scales for every
ordered pair, event and tolerance. Polarization is performed only after
returning to the same compact test and the same finite wall. -/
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

def sampledNormalization (C : MultipletChart Z F) (U : SpinStress V) (K : TensorBasis V)
    (z : ℕ → Momentum) (c : ℂ) : Prop :=
  ∀ p k j (l r : List (SampleLetter K)),
    let x := orderedProbe c (sampleWord C K z l) (sampleWord C K z r)
    readsAt C U z (C.label p (K.basis k)) j x x

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {U : SpinStress V}
    (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)

variable {K : TensorBasis V} {z : ℕ → Momentum} {c : ℂ}
    (cover : pointLabels C) (hz : DenseRange z) (hc : c^2 ≠ (conj c)^2)

include P he hd cover hz hc in
theorem sampled_exact (data : sampledNormalization C U K z c)
    (a : ι) {g : SpaceTest} (hg : HasCompactSupport ⇑g) {s t : ℝ}
    (hk : tsupport g ⊆ localCone s) (hs : s < t) (ht : 1 ≤ t) (j : HookIdx) :
    C.measuredStress U a g j t = probeWord (Z.fields.smear a g).act (Z.fields.raisedP j) := by
  let D := wallError C U j t
  let L : Module.End ℂ (Module.End ℂ J.resolution.smooth) :=
    Complex.I • (LinearMap.mulLeft ℂ D - LinearMap.mulRight ℂ D)
  rw [MultipletChart.measuredStress,← sub_eq_zero,← map_sub]
  change L (Z.fields.smear a g).act = 0
  apply basis_read_zero K cover L hg _ a
  intro p k
  let i := C.label p (K.basis k)
  obtain ⟨A,hA⟩ := C.test_back (upperStress U j 0) (fixedProfile_compact ht)
  have hd' : CoreAdjoint D (A - Z.fields.raisedP j) := hA.sub (Z.raised_adjoint j)
  let W := probeWord (Z.fields.smear i g).act D
  obtain ⟨W',hW⟩ := (show CoreAdjoint _ _ from (Z.fields.smear i g).formal).probe hd'
  change W = 0
  apply separate_action (K := K) hz cover hW
  apply phase_recovery (sampleWord C K z) W hc
  intro l r
  exact recover_read P he hd hz (data p k j l r) hg hk hs ht

include P he hd cover hz hc in
theorem sampled_iff :
    sampledNormalization C U K z c ↔ C.translationLimit U := by
  constructor
  · intro data a g hg j d _ x y
    obtain ⟨r,hr⟩ := cone_of_compact hg
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hn'
    rw [sampled_exact P he hd cover hz hc data a hg hr hn hn' j]
  · intro h p k j l r
    exact samples_of_translation P h he hd z _ j _ _

#print axioms XuGap.NativeSchwartz.sampledNormalization
#print axioms XuGap.NativeSchwartz.sampled_exact
#print axioms XuGap.NativeSchwartz.sampled_iff

end XuGap.NativeSchwartz
