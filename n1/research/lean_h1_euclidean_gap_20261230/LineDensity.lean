import LineFrequency
import LineAxis
import NullEvent

/-!
# Absolute continuity along every nonzero line

Restrict the vector measure to nonzero energy *before* pushing it
forward. In particular this controls the zero-frequency fiber of a
spacelike or lightlike translation, including the collinear case.
-/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace
namespace XuGap

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

def JointSpectrum.linePart (S : JointSpectrum H) (x : FourMomentum) (v : H) : Measure ℝ :=
  ((S.μ v).restrict {p | p.1 ≠ 0}).map (lineFrequency x)

theorem JointSpectrum.line_finite (S : JointSpectrum H) (x : FourMomentum) (v : H) :
    IsFiniteMeasure (S.linePart x v) := by
  letI := S.finite v
  unfold linePart
  infer_instance

variable [SeparableSpace L] (A : LorentzAction S L)

include A in
theorem LorentzAction.line_ac {x : FourMomentum} (hx : x ≠ 0) (v : H) :
    S.linePart x v ≪ volume := by
  obtain ⟨n,hn,hm,hp⟩ := line_axis x hx
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  let f := lineFrequency x
  have hf : Measurable f := (frequency_cont x).measurable
  let E := {p : FourMomentum | p.1 ≠ 0} ∩ f ⁻¹' s
  have hE : MeasurableSet E :=
    ((measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst).inter (hs.preimage hf)
  let μ := fun i => S.μ ((A.motion (denseSeq L i)).W v)
  letI : ∀ i, IsFiniteMeasure (μ i) := fun _ => S.finite _
  obtain ⟨u,hu,all⟩ := select_positive_event μ (fun p z => rapidityMap n z p)
    (lifted_boost_measurable n) hE (fun p => boost_line_null x p n hm hp hz)
  obtain ⟨g,hg⟩ := A.boost n hn u hu
  rw [JointSpectrum.linePart,Measure.map_apply hf hs,Measure.restrict_apply (hs.preimage hf),
    inter_comm,JointSpectrum.event_zero hE]
  refine A.event_orbit hE v g ?_
  rw [hg]
  exact all

#print axioms XuGap.JointSpectrum.linePart
#print axioms XuGap.JointSpectrum.line_finite
#print axioms XuGap.LorentzAction.line_ac
end XuGap
