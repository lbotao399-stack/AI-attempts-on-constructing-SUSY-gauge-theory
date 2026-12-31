import ChargeLimit.LawBounds
import ChargeLimit.TableMean

/-! Ordered scalar measurability implies boundary measurability for
every Schwartz word, with no cutoff uniformity at the boundary. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
open Physical GNS

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}
  {E : Data} {L : Regulators} {w : Word}

lemma WightmanData.read (h : WightmanData E) (hw : CompactWord w) :
    (Input.ofWord hw).Reconstruction E (E.moment w) := by
  let W := h.wightman h.energy
  rw [← h.number (kin W),← input_value W hw]
  exact ((Input.ofWord hw).reconstruction W).congr ((Input.ofWord hw).grid_agrees (h.agrees _))

def MeasuredData (P : Measure S) (D : S → Data) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    AEStronglyMeasurable (fun s => (D s).get l f) P

namespace MeasuredData
variable (h : MeasuredData P D) (hs : ∀ᵐ s ∂P, WightmanData (D s))
include h hs

lemma compact (hw : CompactWord w) : AEStronglyMeasurable (fun s => (D s).moment w) P := by
  let u := Input.ofWord hw
  have hi (m : ℕ) : AEStronglyMeasurable (fun s => u.interior (D s) m) P :=
    measurable_read (a:=fun s => u.grid (D s) m) (v:=endpoint (u.scale m))
      (fun n => h _ _ (u.ordered m n)) (hs.mono fun _ g => (g.read hw).converges m)
  exact aestronglyMeasurable_of_tendsto_ae atTop hi (hs.mono fun _ g => (g.read hw).boundary)

theorem word (v : Word) : AEStronglyMeasurable (fun s => (D s).moment v) P := by
  obtain ⟨B⟩ := test_family_exists
  refine B.extend_word (fun t => AEStronglyMeasurable (fun s => (D s).moment t) P)
    ?_ (fun c => h.compact hs (B.compact c)) v
  intro a b l
  apply IsSeqClosed.isClosed
  intro u f hu ht
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n s => (D s).moment (a ++ (l,u n)::b)) hu ?_
  filter_upwards [hs] with s g
  have hg : LocalMoments (D s).moment := ⟨(moment_axioms g).fields,g.numbers.invariant⟩
  exact ((hg.slot a b l).continuous.tendsto f).comp ht

theorem integrable [IsFiniteMeasure P] (hb : WordBounds P (fun s => (D s).moment))
    (v : Word) : Integrable (fun s => (D s).moment v) P := by
  obtain ⟨C,_,hc⟩ := hb v
  exact (integrable_const C).mono' (h.word hs v) hc

end MeasuredData

theorem SignedLimits.measured (h : SignedLimits L P D) : MeasuredData P D :=
  fun _ _ hf => (h.limits _ _ hf).1.aestronglyMeasurable

end ChargeLimit.Ordered
