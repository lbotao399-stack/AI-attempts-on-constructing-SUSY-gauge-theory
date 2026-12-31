import ChargeLimit.WardLimit
import ChargeLimit.MomentConstruction

/-! A law of actual Wightman theories with one common triple of
coefficients. An exceptional set may be replaced by one good model,
so validity can be required for every point of the indexing space. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS Tubes
variable {B : TestFamily} {L : Regulators} {z y w : ℂ}
  {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data}

theorem SignedLimits.representatives (h : SignedLimits L P D) (F : QuantumTheory → Prop)
    (hb : WordBounds P (fun s => (D s).moment))
    (hs : ∀ᵐ s ∂P, ∃ T, F T ∧ ∀ k, Agrees (D s) (sector T) k) :
    ∃ R : S → QuantumTheory, SignedLimits L P (fun s => sector (R s)) ∧
      WordBounds P (fun s => (sector (R s)).moment) ∧ ∀ s, F (R s) := by
  classical
  haveI := h.probability
  obtain ⟨s₀,T,hT,_⟩ := hs.exists
  let A (s : S) := ∃ M, F M ∧ ∀ k, Agrees (D s) (sector M) k
  have he (s : S) : ∃ M, F M ∧ (A s → ∀ k, Agrees (D s) (sector M) k) := by
    by_cases ha : A s
    · obtain ⟨M,hM,hm⟩ := ha
      exact ⟨M,hM,fun _ => hm⟩
    exact ⟨T,hT,fun h' => (ha h').elim⟩
  choose R hr hm using he
  have hh : Matches P D R := hs.mono hm
  refine ⟨R,h.congr hh,?_,hr⟩
  intro v
  obtain ⟨C,hC,hv⟩ := hb v
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,hh] with s hu ha
  rwa [← (ha v.length).moment v]

def ChargedLaw (L : Regulators) (z y w : ℂ) (F : QuantumTheory → Prop) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (R : S → QuantumTheory),
    SignedLimits L P (fun s => sector (R s)) ∧
    WordBounds P (fun s => (sector (R s)).moment) ∧
    ∀ s, (IsWightman (R s) ∧
      (∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w)) ∧ F (R s)

theorem ward_limit_iff (B : TestFamily) :
    WardLimit B L z y w ↔ ChargedLaw L z y w (fun _ => True) := by
  rw [ward_law_iff B]
  constructor
  · rintro ⟨S,_,P,D,h,hb,hs⟩
    let F (T : QuantumTheory) := (IsWightman T ∧
      (∃ a : Supersymmetry T, a.z = z ∧ a.y = y ∧ a.w = w)) ∧ True
    have ha : ∀ᵐ s ∂P, ∃ T, F T ∧ ∀ k, Agrees (D s) (sector T) k := by
      filter_upwards [hs] with s hu
      obtain ⟨T,W,hc,ht⟩ := (charged_iff _).mp hu
      exact ⟨T,⟨⟨W,hc⟩,trivial⟩,ht⟩
    exact ⟨S,inferInstance,P,h.representatives F hb ha⟩
  rintro ⟨S,_,P,R,h,hb,hs⟩
  exact ⟨S,inferInstance,P,_,h,hb,Eventually.of_forall fun s => (charged_iff _).mpr
    ⟨R s,(hs s).1.1,(hs s).1.2,fun _ _ _ _ => rfl⟩⟩

theorem WardLimit.running (h : WardLimit B L z y w)
    (hr : ∀ {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data},
      SignedLimits L P D → (∀ᵐ s ∂P, WightmanData (D s)) → ∀ᵐ s ∂P, RunningData (D s)) :
    ChargedLaw L z y w Interacting := by
  obtain ⟨S,_,P,D,hl,hb,hs⟩ := (ward_law_iff B).mp h
  let F (T : QuantumTheory) := (IsWightman T ∧
    (∃ a : Supersymmetry T, a.z = z ∧ a.y = y ∧ a.w = w)) ∧ Interacting T
  have ha : ∀ᵐ s ∂P, ∃ T, F T ∧ ∀ k, Agrees (D s) (sector T) k := by
    filter_upwards [hs,hr hl (hs.mono fun _ => And.left)] with s hu hv
    obtain ⟨T,W,⟨a,ha⟩,ht⟩ := (charged_iff _).mp hu
    refine ⟨T,⟨⟨W,a,ha⟩,(interacting_iff_two W a).mpr ?_⟩,ht⟩
    rw [← moment_of_agrees W ht]
    exact hv.2
  exact ⟨S,inferInstance,P,hl.representatives F hb ha⟩

theorem ChargedLaw.construct (h : ChargedLaw L z y w Interacting) :
    Paper.SuperYangMills := by
  obtain ⟨S,_,P,R,hl,_,hs⟩ := h
  refine ⟨L.c,L.N,L.a,L.β,L.Z,S,inferInstance,P,R,hl.cutoff,hl.positive,hl.spacing,
    hl.period,hl.coupling,hl.parity,hl.probability,?_,hl.limits⟩
  exact Eventually.of_forall fun s => ⟨(hs s).1.1,(hs s).2,⟨(hs s).1.2.choose⟩⟩

theorem WardLimit.separated (h : WardLimit B L z y w) {g : Test}
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    ChargedLaw L z y w Interacting :=
  h.running fun hl hw => hl.running_euclidean hw hg hi (by norm_num) (he.estimates hg.compact)

theorem WardLimit.construct (h : WardLimit B L z y w) {g : Test}
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    Paper.SuperYangMills :=
  (h.separated hg hi he).construct

end ChargeLimit.Ordered
