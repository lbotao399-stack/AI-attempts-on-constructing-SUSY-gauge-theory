import ChargeLimit.SectorRead

/-! The sector need not be given as a measurable map into a space
of Hilbert theories. Measurability of *ordered* Schwinger numbers
suffices, and they are already integrable in the target statement. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Ordered
open Physical Moment

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def OrderedMeasurable (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∀ {k : ℕ}, k ≤ 6 → ∀ (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    AEStronglyMeasurable (fun s => (T s).schwinger l f) P

variable (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hm : OrderedMeasurable P T)
include hw hm

lemma input_measurable {k : ℕ} (hk : k ≤ 6) (u : Input k) :
    AEStronglyMeasurable (fun s => u.evaluate (sector (T s))) P := by
  have hi (m : ℕ) : AEStronglyMeasurable (fun s => u.interior (sector (T s)) m) P :=
    measurable_read (a:=fun s => u.grid (sector (T s)) m) (v:=endpoint (u.scale m))
      (fun n => hm hk _ _ (u.ordered m n)) (hw.mono fun _ W => (u.reconstruction W).converges m)
  apply aestronglyMeasurable_of_tendsto_ae atTop hi
  filter_upwards [hw] with s W
  rw [(u.reconstruction W).eq]
  exact (u.reconstruction W).boundary

lemma expansion_measurable (e : Expansion 6) :
    AEStronglyMeasurable (fun s => Expansion.number (sector (T s)) e) P := by
  induction e with
  | nil => exact aestronglyMeasurable_const
  | cons p e ih =>
    simp only [Expansion.number,List.map_cons,List.sum_cons]
    exact ((input_measurable hw hm p.2.short p.2.input).const_mul _).add ih

lemma observe_measurable {A : Moment.Family} (h : A ∈ words 6) :
    AEMeasurable (fun s => Ordered.observe (sector (T s)) h) P :=
  (expansion_measurable hw hm (fixed h)).aemeasurable

theorem bank_measurable (B : TestFamily) :
    AEMeasurable (fun s => measurements B (sector (T s))) P := by
  apply AEMeasurable.prodMk
  · exact aemeasurable_pi_lambda _ fun q => aemeasurable_pi_lambda _ fun j =>
      observe_measurable hw hm (sampled_mem (B.six q) j)
  · exact aemeasurable_pi_lambda _ fun j => observe_measurable hw hm (sampled_mem clock_mem j)

end ChargeLimit.Ordered
