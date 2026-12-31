import ChargeLimit.ScreenPoint
import ChargeLimit.ScreenTarget

/-! An exact criterion with variable coefficients and no uniform bounds on the sectors. The four-order assertion concerns only the extra Ward tests. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

def Point (B : TestFamily) (D : Data) :=
  let p := (Intrinsic.canonical B D).triple
  0 < p.2.2 ∧ cost B D.moment p = 0

theorem point_congr (B : TestFamily) (h : ∀ k, allows k → Agrees D E k) :
    Point B D ↔ Point B E := by
  dsimp only [Point]
  rw [Intrinsic.canonical_congr B (h 2 (.inl rfl)) (h 3 (.inr (.inl rfl))),score_congr h]

theorem point_iff (B : TestFamily) (D : Data) :
    RunningData D ∧ Point B D ↔ Intrinsic.Normalized B D := by
  constructor
  · rintro ⟨hr,hp,hc⟩
    have hh := (on_data hr.1 hp).mp hc
    obtain ⟨T,W,⟨a,_⟩,ha⟩ := (charged_iff D).mp ⟨hr.1,hh⟩
    have hi : Interacting T := (interacting_iff_two W a).mpr
      ((moment_of_agrees W ha) ▸ hr.2)
    exact (Intrinsic.normalized_iff B D).mpr
      ((running_valid_iff B D).mpr ⟨T,⟨W,hi,⟨a⟩⟩,ha⟩)
  rintro ⟨hr,hg,hw⟩
  have ha := moment_axioms hr.1
  have he := (Ward.counted_iff B ⟨ha.fields,ha.invariant⟩).mp hw
  exact ⟨hr,hg.2.2.1,(on_data (B:=B) (p:=(Intrinsic.canonical B D).triple)
    hr.1 hg.2.2.1).mpr he⟩

def Construction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
    SignedLimits L P D ∧ ∀ᵐ s ∂P, RunningData (D s) ∧ Point B (D s)

theorem exact_criterion (B : TestFamily) : Paper.SuperYangMills ↔ Construction B := by
  rw [Intrinsic.criterion B]
  unfold Intrinsic.Construction Construction
  simp only [point_iff]

end ChargeLimit.Screen
