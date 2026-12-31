import ChargeLimit.ScalarConstruction
import ChargeLimit.WickTarget

/-! Attain the Ward fit before asking for a four-point witness.
The nonzero connected two-point test suffices to prevent collapse of
the normalization. The same argument works for an unseparated table. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Physical.TestFamily
open CoreDomain
variable (B : TestFamily) {T : QuantumTheory}

theorem automatic_two (W : IsWightman T) (hi : Connected (kin W))
    {z y w : ℂ} (h : ∀ p, B.Pass (kin W) z y w p) : w ≠ 0 := by
  let M := wightman (kin W) W
  have ha (p : B.Probe) : B.Pass (kin M) z y w p := (B.pass_on_core _ _ z y w p).mpr (h p)
  obtain ⟨c,hb,hm⟩ := B.laws (W:=M) (word_domain (kin W) (base W)) ha
  exact forced_normalization M hi hb hm

theorem mean_two {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
    {M : Moment.Functional} (h : Moment.Represents P R 6 M)
    (hw : ∀ᵐ s ∂P, ∃ W : IsWightman (R s), Connected (kin W))
    (hf : ∀ s : B.MomentBatch, B.MeanFit M s.val) :
    ∃ x : Fit, ∀ᵐ s ∂P, ∃ W : IsWightman (R s),
      WardData (kin W) (x 0) (x 1) (x 2) := by
  have ha : ∀ᵐ s ∂P, IsWightman (R s) := hw.mono fun _ hs => hs.choose
  obtain ⟨s,hs⟩ := B.determining_mean M
  obtain ⟨x,hx⟩ := B.mean_attain h ha hs (hf s)
  obtain ⟨hz,ht⟩ := (B.meanData_zero _ _ _).mp hx
  have ho := (B.mean_operators h ha x 1 ht).mp ((hs _ _ _ _).mp hz)
  refine ⟨x,?_⟩
  filter_upwards [hw,ho,(h.cost_zero ha x).mp ht] with u hu hp he
  obtain ⟨W,hi⟩ := hu
  rw [Moment.cost_eq (kin W)] at he
  rw [B.all_operators W,B.physical_equations] at hp
  exact ⟨W,(B.all_tests W _ _ _).mpr ⟨B.automatic_two W hi hp,he,hp⟩⟩

end ChargeLimit.Physical.TestFamily

namespace ChargeLimit.Ordered
open Physical
variable (B : TestFamily) {T : QuantumTheory}

theorem ward_two (W : IsWightman T) (hi : Connected (kin W)) (h : statistic B T = 0) :
    ∃ z y w, WardData (kin W) z y w := by
  rw [statistic,defect_zero,passes_iff B (sector_reads W 6)] at h
  have hr : Moment.Represents (Measure.dirac ()) (fun _ => T) 6 (Moment.value T) :=
    ⟨fun _ _ _ => integrable_const _,fun {_} _ => by simp⟩
  obtain ⟨x,hx⟩ := B.mean_two hr (Eventually.of_forall fun _ => ⟨W,hi⟩) h
  obtain ⟨_,_,hw⟩ := hx.exists
  exact ⟨x 0,x 1,x 2,hw⟩

def RunningData (D : Data) : Prop := WightmanData D ∧ RunningTwoPoint D.moment

theorem physical_of_score {D : Data} (h : RunningData D) (he : dataScore B D = 0) :
    PhysicalData D := by
  obtain ⟨W,hi⟩ := h
  let V := W.wightman W.energy
  have hn : RunningTwoPoint (vacuumNumber (kin V)) := by rw [W.number]; exact hi
  rw [dataScore_eq B (T:=W.model) (fun k _ => W.agrees k)] at he
  obtain ⟨z,y,w,hz⟩ := ward_two B V hn.1 he
  obtain ⟨a,_⟩ := (ward_iff (W:=W.baseModel) W.words).mp hz
  exact ⟨W,hi,by rw [← W.number (kin V)]; exact odd_witness V a hn.1⟩

theorem running_valid_iff (D : Data) : RunningData D ∧ dataScore B D = 0 ↔
    ∃ T : QuantumTheory, ValidSector T ∧ ∀ k, Agrees D (sector T) k := by
  rw [← valid_iff B]
  exact ⟨fun h => ⟨physical_of_score B h.1 h.2,h.2⟩,fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩

end ChargeLimit.Ordered
