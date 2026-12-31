import ChargeLimit.PeriodSeries

/-! Measured energy selection, flat vanishing, all orders of
the gap induction, and the spectrum for one joint extraction. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open Gaps
variable {D : Type} [AddCommGroup D] [Module ℂ D] {α : ℕ → Type}
variable {P : Setup D} {V : Series D α} {G : Entries D} {f : Table α}
variable {i u v : ℕ → ℕ} {E : ℕ → ℝ}

structure Result (P : Setup D) (V : Series D α) (E : ℕ → ℝ)
    (G : Entries D) (f : Table α) : Prop extends Record P V G f where
  zero : Tendsto E atTop (𝓝 0)
  measured : ∃ g₄ H N C L, Measured (meters V) E g₄ H N C L ∧
    Flat.CurrentSides N H ∧ flux g₄ H = 0
  calculus : Gaps.Calculus G P.S P.q P.χ
  laws : Gaps.Laws G P.S P.q (collected f)

def Certified (P : Setup D) (V : Series D α) (E : ℕ → ℝ) :=
  ∃ G f, Result P V E G f

theorem Record.result (h : Record P V G f) (d : MeasuredTests P V E)
    (he : Tendsto E atTop (𝓝 0)) (hu : ∃ K : ℝ, ∀ᶠ i in atTop, (meters V i).coeff ≤ K) :
    Result P V E G f := by
  obtain ⟨g₄,H,N,C,L,hm,hc,ht⟩ := d
  have hz := hm.zero he hu
  have ha := (h.form.calculus_iff h.positive).mp ht.derivatives
  have hs := h.form.flat h.functions h.positive hm ht.calibration ht.samples hz hc
  have hp := (h.functions.rotation ht.symmetry).plane hs
  have hu := (h.form.insert h.functions ht.cut).system ha ht.commute ht.grade
    (h.form.join h.functions ht.join)
  exact ⟨h,he,⟨g₄,H,N,C,L,hm,hc,hz⟩,ha,
    (hu.ward hp).distinct h.functions.regular (h.functions.exchange ht.symmetry),
    hu.mates hp,hu.pauli hp,hu.words hp⟩

theorem Result.retain (h : Result P (V ∘ u) (E ∘ u) G f) (hr : Retains u v) :
    Result P (V ∘ v) (E ∘ v) G f := by
  obtain ⟨g₄,H,N,C,L,hm,hc,hz⟩ := h.measured
  exact ⟨h.toRecord.retain hr,hr.limit E h.zero,
    ⟨g₄,H,N,C,L,hm.retain (Y := meters V) hr,hc,hz⟩,h.calculus,h.laws⟩

theorem Certified.retain (h : Certified P (V ∘ u) (E ∘ u)) (hr : Retains u v) :
    Certified P (V ∘ v) (E ∘ v) := by
  obtain ⟨G,f,hg⟩ := h
  exact ⟨G,f,hg.retain hr⟩

theorem Bounds.refine [∀ n, Countable (α n)] (h : Bounds P V)
    (he : Tendsto E atTop (𝓝 0)) (hu : ∃ K : ℝ, ∀ᶠ i in atTop, (meters V i).coeff ≤ K)
    (hd : ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
      MeasuredTests P (V ∘ i ∘ j) (E ∘ i ∘ j)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ Certified P (V ∘ i) (E ∘ i) := by
  obtain ⟨i,hi,G,f,hf⟩ := h.extract
  obtain ⟨j,hj,hc⟩ := hd i hi
  obtain ⟨K,hk⟩ := hu
  have ht := (hi.comp hj).tendsto_atTop
  exact ⟨i ∘ j,hi.comp hj,G,f,(hf.further hj).result hc (he.comp ht) ⟨K,ht.eventually hk⟩⟩

end ChargeLimit.Heat.Period
