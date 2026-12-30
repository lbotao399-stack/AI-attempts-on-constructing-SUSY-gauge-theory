import XuGap.ForwardSea
import XuGap.ForwardRows

/-!
# The complete positive envelope and two retained occupation norms
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

structure Output (n : ℕ) (S : Type) [MeasurableSpace S] where
  I : Type
  y : S → I → Line n
  l : List I
  good : ∀ i, RegularLine (fun s => y s i)

theorem pull_regular {n : ℕ} {p : T → S} (hp : Measurable p) {x : S → Line n}
    (hx : RegularLine x) : RegularLine (fun v => x (p v)) := by
  have lift {f : S → ℂ} (h : Limited f) : Limited (fun v => f (p v)) := by
    obtain ⟨a,ha⟩ := h.2
    exact ⟨h.1.comp hp,a,fun _ => ha _⟩
  exact ⟨fun i => lift (hx.1 i),lift hx.2⟩

def Output.read {n : ℕ} (Y : Output n S) (p : T → S) (hp : Measurable p) : Output n T :=
  ⟨Y.I,Y.y ∘ p,Y.l,fun i => pull_regular hp (Y.good i)⟩

def transported {m n : ℕ} {B : S → Block m n} (hB : Transport B)
    {I : Type} (x : I → Line m) (l : List I) : Output n S :=
  ⟨I,fun w i => hB.pull (fun _ => x i) w,l,fun i => hB.endpoint (x i)⟩

variable (r : XuGap.ActualU1FiniteRegulator) (H : Law r.geometry.n S)
    (Y : Output r.geometry.n S) (m : ℝ)

def fullRead (s : S) : ℝ := positiveRead r m (Y.l.map (Y.y s)) [] (H.bare s)

def fullDensity (s : S) : ℝ≥0∞ := ENNReal.ofReal (fullRead r H Y m s)

def envelope : Measure S := H.μ.withDensity (fullDensity r H Y m)

def physicalNorm (s : S) : ℝ :=
  chargeWeight r m (H.bare s) * √(fullSquares (fieldKet (H.bare s) m) (Y.l.map (Y.y s)) 1)

def insertedNorm (s : S) : ℝ :=
  chargeWeight r m (H.bare s) * √(fullSquares (inserted (H.bare s) m) (Y.l.map (Y.y s)) 1)

theorem full_measurable : Measurable (fullRead r H Y m) := by
  let x : S → Empty → Line r.geometry.n := fun _ i => i.elim
  have hx : ∀ i, RegularLine (fun s => x s i) := fun i => i.elim
  have h : Measurable (fun s => (fullRead r H Y m s : ℂ)) :=
    (limited_tickets r m H.measurable Y.good hx Y.l []).1
  exact Complex.continuous_re.measurable.comp h

theorem full_density_measurable : Measurable (fullDensity r H Y m) :=
  (full_measurable r H Y m).ennreal_ofReal

#print axioms XuGap.Forward.Output
#print axioms XuGap.Forward.pull_regular
#print axioms XuGap.Forward.Output.read
#print axioms XuGap.Forward.transported
#print axioms XuGap.Forward.fullRead
#print axioms XuGap.Forward.fullDensity
#print axioms XuGap.Forward.envelope
#print axioms XuGap.Forward.physicalNorm
#print axioms XuGap.Forward.insertedNorm
#print axioms XuGap.Forward.full_measurable
#print axioms XuGap.Forward.full_density_measurable

end XuGap.Forward
