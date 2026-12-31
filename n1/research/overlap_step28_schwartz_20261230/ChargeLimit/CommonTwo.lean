import ChargeLimit.RunningConstruction

/-! A common Ward fit to a signed table is a sufficient condition.
Sector separation is still used for reconstruction. Finite mixtures
need no uniform bounds on continuation across sectors. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
  {D : S → Data} {T : S → QuantumTheory} {L : Regulators}

lemma moment_of_agrees {E : Data} {R : QuantumTheory} (W : IsWightman R)
    (ha : ∀ k, Agrees E (sector R) k) : E.moment = vacuumNumber (kin W) :=
  funext fun w => ((ha w.length).moment w).trans (sector_moment W w)

lemma score_of_ward {E : Data} {R : QuantumTheory} (W : IsWightman R)
    (ha : ∀ k, Agrees E (sector R) k) (hi : RunningTwoPoint E.moment)
    {z y w : ℂ} (he : WardData (kin W) z y w) : dataScore B E = 0 := by
  let M := CoreDomain.wightman (kin W) W
  have hm : ∀ k, Agrees E (sector (CoreDomain.model (kin W))) k := ha
  have hw := (CoreDomain.ward_data (kin W) (kin M) z y w).mpr he
  obtain ⟨a,_⟩ := (ward_iff (W:=base M) (CoreDomain.word_domain (kin W) (base W))).mp hw
  rw [moment_of_agrees M hm] at hi
  exact ((running_valid_iff B E).mpr
    ⟨_,⟨M,(interacting_iff_two M a).mpr hi,⟨a⟩⟩,hm⟩).2

theorem SignedLimits.averages (h : SignedLimits L P D)
    (hm : Matches P D T) (k : ℕ) : Averages P T L.table k := by
  intro l f hf
  have he : (fun s => (D s).get l f) =ᵐ[P] fun s => (T s).schwinger l f :=
    hm.mono fun _ ht => ht k l f hf
  rw [← integral_congr_ae he]
  exact ⟨(h.limits l f hf).1.congr he,(h.limits l f hf).2.limUnder_eq⟩

theorem SignedLimits.common_two (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hm : Matches P D T)
    (hi : ∀ᵐ s ∂P, RunningTwoPoint (D s).moment) (hc : Controlled P T 6)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  have hs : ∀ᵐ s ∂P, RunningData (D s) := by
    filter_upwards [hw,hm,hi] with s W ha hu
    exact ⟨numbers_of_sector W ha,hu⟩
  have hn : ∀ᵐ s ∂P, ∃ W : IsWightman (T s), Connected (kin W) := by
    filter_upwards [hw,hm,hi] with s W ha hu
    rw [moment_of_agrees W ha] at hu
    exact ⟨W,hu.1⟩
  have ha : ∀ {k}, k ≤ 6 → Averages P T L.table k := fun {_} _ => h.averages hm _
  obtain ⟨M,hM⟩ := (controlled_raw hw ha hc).represents
  obtain ⟨x,hx⟩ := B.mean_two hM hn ((passes_iff B ((reads_iff hw ha hc).mpr hM)).mp hp)
  refine h.running_construct B hs (integral_eq_zero_of_ae ?_)
  filter_upwards [hx,hm,hi] with s he hu hv
  obtain ⟨W,hw'⟩ := he
  exact score_of_ward B W hu hv hw'

theorem SignedLimits.finite_two [Finite S] (h : SignedLimits L P D)
    (hs : ∀ᵐ s ∂P, RunningData (D s))
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  haveI := h.probability
  obtain ⟨R,hw,hm⟩ := h.models (hs.mono fun _ => And.left)
  exact h.common_two B hw hm (hs.mono fun _ => And.right)
    ((FiniteSectors.of_finite P R).controlled hw 6) hp

end ChargeLimit.Ordered
