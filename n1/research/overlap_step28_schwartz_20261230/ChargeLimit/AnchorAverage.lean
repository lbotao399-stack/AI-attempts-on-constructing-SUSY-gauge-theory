import ChargeLimit.AnchorWitness
import ChargeLimit.OneFieldLaw

/-! There is a single visible choice in the aggregate even when individual sectors use different choices. Only positivity, countability and wordwise means enter this selection. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Tubes
variable {B : TestFamily} {m : Word → ℂ}
  {S : Type} [MeasurableSpace S] {P : Measure S} {M : S → Word → ℂ}
  {L : Regulators} {g : Test} {z y w : ℂ}

instance (B : TestFamily) : Countable (Port B) := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  let f : Location B 4 × Location B 2 → Port B := fun a => ⟨a.1,a.2⟩
  have hs : Function.Surjective f := fun p => ⟨(p.d,p.a),rfl⟩
  exact hs.countable

lemma visible_mean [IsProbabilityMeasure P] (hm : WordMean P M m)
    (hs : ∀ᵐ s ∂P, Flat B (M s)) : ∃ p : Port B, p.Visible m := by
  have hl : ∀ᵐ s ∂P, LocalMoments (M s) := hs.mono fun _ h => h.1
  have hu (i : B.Insertion) (x : Fit) (he : atFit m (some (.inl i)) x = 0) :
      ∀ᵐ s ∂P, atFit (M s) (some (.inl i)) x = 0 := by
    have hh : Ward.error B m (x 0) (x 1) (x 2) i [] = 0 := Complex.ofReal_eq_zero.mp he
    have hh' : ∀ᵐ s ∂P, Ward.error B (M s) (x 0) (x 1) (x 2) i [] = 0 :=
      (hm.square_zero hl _).mp hh
    exact hh'.mono fun _ h => Complex.ofReal_eq_zero.mpr h
  by_contra! hn
  have ht : ∀ᵐ s ∂P, ∀ p : Port B, ¬ p.Visible (M s) := by
    refine ae_all_iff.mpr fun p => ?_
    by_cases hd : atFit m (p.probe 0) ![0,1,0] = 0
    · exact (hu p.div ![0,1,0] hd).mono fun _ he hv => hv.1 he
    have ha : atFit m (p.probe 1) ![0,0,1] = 0 :=
      Classical.byContradiction fun h => hn p ⟨hd,h⟩
    exact (hu p.single ![0,0,1] ha).mono fun _ he hv => hv.2 he
  obtain ⟨s,hh,he⟩ := (hs.and ht).exists
  obtain ⟨p,hp⟩ := visible hh
  exact he p hp

theorem law_signal (h : WardLimit B L z y w)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    ∃ p : Port B, p.Signal (Screen.clip L.table.moment) := by
  obtain ⟨hb,ht⟩ := (ward_table B).mp h
  have hl : LocalMoments L.table.moment := ⟨hb.tests.1.fields,hb.tests.1.invariant⟩
  obtain ⟨S,_,P,D,hs,_,hw,hm⟩ := hb.law
  haveI := hs.probability
  have hr := hs.running_euclidean hw hg hi (by norm_num) (he.estimates hg.compact)
  have hl' : ∀ᵐ s ∂P, LocalMoments (D s).moment :=
    hw.mono fun _ H => ⟨(moment_axioms H).fields,(moment_axioms H).invariant⟩
  have hf : ∀ᵐ s ∂P, Flat B (D s).moment := by
    filter_upwards [hl',hr,(hm.ward_iff hl' z y w).mp ht] with s ha hu hv
    exact ⟨ha,(moment_axioms hu.1).ergodic,hu.2,z,y,w,(finite_iff ha B).mpr hv⟩
  obtain ⟨p,hp⟩ := visible_mean hm hf
  have hu : p.Solves L.table.moment ![z,y,w] := probes_zero ((algebra_iff hl B).mpr ht) p
  exact ⟨p,(p.signal_congr (Screen.clip_eq _)).mpr (p.signal hl hp hu ht.nonzero)⟩

end ChargeLimit.Stability
