import ChargeLimit.AnchorTrials
import ChargeLimit.AnchorWitness

/-! Exact sectorwise construction from repeated batches of four. The first three tests are fixed within a sector. All four refer to the same trial at the same stage. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {B : TestFamily} {m : Word → ℂ} {ι : Type} {l : Filter ι} {M : ι → Word → ℂ}

def Four (B : TestFamily) (m : Word → ℂ) (l : Filter ι) (M : ι → Word → ℂ) : Prop :=
  ∃ p : Port B, p.Signal (Screen.clip m) ∧ p.Trials l M

theorem four_iff [l.NeBot] (hl : LocalMoments m) (he : Ergodic (entry m))
    (hr : RunningTwoPoint m) (hm : Screen.Wordwise l M (Screen.clip m)) :
    Four B m l M ↔ Flat B m := by
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨u,hu⟩ := p.solution hl hp hm ht
    have hw := OneField.nonzero (z:=u 0) (y:=u 1) (w:=u 2) hl he hr.1 hu
    have ha : Algebra B m (u 0) (u 1) (u 2) := all_iff.mp ⟨hw,hu⟩
    exact ⟨hl,he,hr,u 0,u 1,u 2,ha.congr (fun b hb => (Screen.clip_eq _ b hb).symm)⟩
  intro h
  obtain ⟨p,hp⟩ := exists_signal h
  obtain ⟨_,_,_,z,y,w,ha⟩ := h
  exact ⟨p,hp,p.trials_of_zero (u:=![z,y,w]) hm (all_iff.mpr ha).2⟩

def Sector (B : TestFamily) (m : Word → ℂ) : Prop :=
  LocalMoments m ∧ Ergodic (entry m) ∧ RunningTwoPoint m ∧
    ∃ p : Port B, p.Signal (Screen.clip m) ∧ ∀ c : Clause B, ∀ ε : ℝ, 0 < ε →
      ∃ q : RationalFit, ‖p.errors c (Screen.clip m) (rationalFit q)‖ < ε

theorem sector_iff : Sector B m ↔ Flat B m := by
  constructor
  · rintro ⟨hl,he,hr,p,hp,hq⟩
    let hm : Screen.Wordwise (atTop : Filter ℕ) (fun _ => Screen.clip m) (Screen.clip m) :=
      fun _ => tendsto_const_nhds
    exact (four_iff hl he hr hm).mp ⟨p,hp,fun c ε hε =>
      (Eventually.of_forall fun _ => hq c ε hε).frequently⟩
  intro h
  have hm : Screen.Wordwise (atTop : Filter ℕ) (fun _ => Screen.clip m) (Screen.clip m) :=
    fun _ => tendsto_const_nhds
  obtain ⟨p,hp,ht⟩ := (four_iff h.1 h.2.1 h.2.2.1 hm).mpr h
  exact ⟨h.1,h.2.1,h.2.2.1,p,hp,fun c ε hε => (ht c ε hε).exists.choose_spec⟩

def Construction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => Tubes.euclidean (M s)) ∧ ∀ᵐ s ∂P, Sector B (M s)

theorem criterion (B : TestFamily) : Paper.SuperYangMills ↔ Construction B := by
  rw [OneField.scalar_criterion B]
  unfold OneField.ScalarConstruction Construction
  simp only [sector_iff]

end ChargeLimit.Stability
