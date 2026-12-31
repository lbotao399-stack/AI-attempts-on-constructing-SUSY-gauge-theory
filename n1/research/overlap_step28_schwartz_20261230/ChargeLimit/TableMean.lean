import ChargeLimit.CommonTwo
import ChargeLimit.ShortMean
import ChargeLimit.PureMean

/-! Recover means of compact words directly from the ordered probes.
We do not assume a unique vacuum, an analytic continuation, or even
an operator model for the *unseparated* table. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS

open Classical in
def Data.compactNumber (D : Data) (w : Word) :=
  if h : CompactWord w then (Input.ofWord h).evaluate D else 0

lemma Data.compact_eq (D : Data) {w : Word} (hw : CompactWord w) :
    D.compactNumber w = (Input.ofWord hw).evaluate D := by
  rw [compactNumber,dif_pos hw]

lemma input_value {T : QuantumTheory} (W : IsWightman T) {w : Word} (hw : CompactWord w) :
    (Input.ofWord hw).moment T = vacuumNumber (kin W) w := by
  rw [Input.moment,Moment.value_eq (kin W),Input.ofWord_word]
  rfl

lemma WightmanData.compact {E : Data} (h : WightmanData E) {w : Word} (hw : CompactWord w) :
    E.compactNumber w = E.moment w := by
  let W := h.wightman h.energy
  rw [Data.compact_eq _ hw,← h.number (kin W),← input_value W hw]
  exact (((Input.ofWord hw).reconstruction W).congr
    ((Input.ofWord hw).grid_agrees (h.agrees _))).eq

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  {D : S → Data} {E : Data} {L : Regulators}

theorem Matches.meanAt (hm : Matches P D T) (hw : ∀ᵐ s ∂P, IsWightman (T s)) {n : ℕ}
    (ha : ∀ {k}, k ≤ n → Averages P T E k) (hc : Controlled P T n) :
    MeanAt P (fun s => (D s).moment) E.compactNumber n := by
  intro w hh hl
  obtain ⟨hi,hr⟩ := (Input.ofWord hh).mean_reconstruction hw (ha hl) (hc hl _)
  have he : (fun s => (Input.ofWord hh).moment (T s)) =ᵐ[P] fun s => (D s).moment w := by
    filter_upwards [hw,hm] with s W hs
    rw [input_value W hh,moment_of_agrees W hs]
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans
    (hr.eq.symm.trans (E.compact_eq hh).symm)⟩

theorem SignedLimits.meanAt (h : SignedLimits L P D) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (hm : Matches P D T) {n : ℕ} (hc : Controlled P T n) :
    MeanAt P (fun s => (D s).moment) L.table.compactNumber n :=
  hm.meanAt hw (fun {_} _ => h.averages hm _) hc

theorem SignedLimits.finite_mean [Finite S] (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) :
    CompactMean P (fun s => (D s).moment) L.table.compactNumber := by
  haveI := h.probability
  obtain ⟨R,hr,hm⟩ := h.models hw
  intro w hh
  exact h.meanAt hr hm ((FiniteSectors.of_finite P R).controlled hr w.length) w hh le_rfl

theorem WightmanData.extreme_ordered (h : WightmanData E) (hm : Matches P D T)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (ha : ∀ k, Averages P T E k)
    (hc : ∀ n, Controlled P T n) : ∀ᵐ s ∂P, ∀ k, Agrees (D s) E k := by
  have hs : ∀ᵐ s ∂P, BasicData (D s) := by
    filter_upwards [hw,hm] with s W he
    exact (numbers_of_sector W he).toBasicData
  refine h.toBasicData.extreme_mean ?_ hs
  intro w hh
  rw [← h.compact hh]
  exact hm.meanAt hw (fun {_} _ => ha _) (hc w.length) w hh le_rfl

end ChargeLimit.Ordered
