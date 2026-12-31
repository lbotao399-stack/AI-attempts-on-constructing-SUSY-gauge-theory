import ChargeLimit.BornScalar
import ChargeLimit.WardMixed

/-! The test and all first derivatives vanish off a compact region
away from the diagonal. No integrability of the bare power at the
origin is used. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open Physical (partialTest partial_eq)

lemma support_weight (h : Free.Probe g) : tsupport (Free.weight g) ⊆ Free.region g := by
  refine closure_minimal ?_ h.region_compact.isClosed
  intro p hp
  by_contra hn
  exact hp (Free.weight_support hn)

lemma compact_piece {E : Type} [NormedAddCommGroup E] (h : Free.Probe g)
    {f : Space × Space → E} (hf : ∀ p ∈ Free.region g, ContinuousAt f p)
    (hz : ∀ p ∉ Free.region g, f p = 0) :
    Continuous f ∧ HasCompactSupport f := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ Free.region g
    · exact hf p hp
    apply (continuousAt_const (y:=(0:E))).congr_of_eventuallyEq
    filter_upwards [h.region_compact.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact hz q hq
  apply h.region_compact.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ h.region_compact.isClosed
  intro p hp
  by_contra hn
  exact hp (hz p hn)

lemma integrable_piece (h : Free.Probe g) {f : Space × Space → ℂ}
    (hf : ∀ p ∈ Free.region g, ContinuousAt f p) (hz : ∀ p ∉ Free.region g, f p = 0) :
    Integrable f := by
  obtain ⟨hc,hk⟩ := compact_piece h hf hz
  exact hc.integrable_of_hasCompactSupport hk

lemma smooth_weight (g : Test) : ContDiff ℝ 1 (Free.weight g) :=
  (((reflect g).smooth 1).comp contDiff_fst).mul ((g.smooth 1).comp contDiff_snd)

lemma derivative_weight (g : Test) (μ : Fin 4) (p : Space × Space) :
    fderiv ℝ (Free.weight g) p (leg μ) = reflect g p.1 * partialTest g μ p.2 := by
  have h := ((reflect g).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).mul
    (g.differentiableAt.hasFDerivAt.comp p hasFDerivAt_snd)
  rw [show Free.weight g = (⇑(reflect g) ∘ Prod.fst) * (⇑g ∘ Prod.snd) from rfl,
    h.fderiv]
  simp [partial_eq,leg,unit]

end ChargeLimit.Born
