import XuGap.SeaStatistics
import XuGap.WardSeaMeasured
import XuGap.SeaHistory
import XuGap.SeaMarked

/-!
# One actual measured experiment on the original gauge draw

r is the physical shifted row, f the incident removal, and b the
prescribed measured birth. Only the displayed spectral arguments
change on replacing r by t. In particular the incident row paired
with r is not paired with t in the comparison.
-/

noncomputable section
open scoped Matrix BigOperators Classical
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.Measured.Window
namespace XuGap.Measured.Sea

structure Experiment (n : ℕ) [NeZero n] (I Ω : Type) [MeasurableSpace Ω] where
  D : History n Ω
  β : ℝ
  m : ℝ
  even : Even n
  pos : 0 < m
  small : m ≤ 1
  r : I → Ω → Test (Slot n)
  t : I → Ω → Test (Slot n)
  f : I → Ω → Test (Slot n)
  b : I → I → Ω → ℂ
  fine : I → I → Bool
  w : I → I → Ω → ℝ → ℂ

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω] (S : Experiment n I Ω)

def Experiment.μ := S.D.tilt S.β S.m

theorem Experiment.prob : IsProbabilityMeasure S.μ :=
  S.D.prob S.β S.m S.even S.pos

theorem Experiment.support : ∀ᵐ U ∂S.μ, gaugeDensity S.β (S.D.link U) ≠ 0 :=
  S.D.support S.β S.m S.even

def Experiment.rest (U : Ω) := contacts
  (fun i => S.f i U) (fun i => S.r i U) (fun i j => S.b i j U)

def Experiment.lineAt (U : Ω) (i j : I) :=
  uncut (S.D.link U) S.m (S.r i U) (S.r j U) + S.rest U i j

def Experiment.draw (U : Ω) := scalarReading (S.lineAt U)

def Experiment.raw (U : Ω) (l : List I) :=
  fieldKet (S.D.link U) S.m ((fieldFrame n).observe
    (fun i => S.f i U) (fun i => S.r i U) (fun i j => S.b i j U) 1 l)

def Experiment.screen (U : Ω) (H : Heights (square (S.D.link U))) : Display I ℝ ℂ where
  grid := H.points
  w i j := S.w i j U
  actual i j := marked (S.D.link U) H (S.r i U) (S.r j U) S.m (S.fine i j)
  refLine i j := marked (S.D.link U) H (S.t i U) (S.t j U) S.m (S.fine i j)

def Experiment.showAt (U : Ω) : Display I ℝ ℂ :=
  if hu : gaugeDensity S.β (S.D.link U) ≠ 0 then S.screen U (seaHeights (S.D.link U) hu)
  else ⟨∅,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

theorem Experiment.show_eq (U : Ω) (hu : gaugeDensity S.β (S.D.link U) ≠ 0) :
    S.showAt U = S.screen U (seaHeights (S.D.link U) hu) := by
  rw [showAt,dif_pos hu]

theorem Experiment.raw_eq (U : Ω) (hu : gaugeDensity S.β (S.D.link U) ≠ 0) (l : List I) :
    S.raw U l = reversal ℂ l.length * (vacuum (S.D.link U) S.m * (S.draw U).full l) :=
  measured_read (S.D.link U) hu S.pos (fun i => S.f i U) (fun i => S.r i U) (fun i j => S.b i j U) l

def Experiment.removed (U : Ω) (i j : I) :=
  line (S.showAt U).grid ((S.showAt U).w i j) ((S.showAt U).actual i j)

theorem Experiment.keep_full (U : Ω) (l : List I) :
    (S.draw U).full l = pairs (S.lineAt U) l := rfl

theorem Experiment.keep_low (U : Ω) (l : List I) :
    (S.draw U).low (S.showAt U) l =
      pairs (fun i j => S.lineAt U i j - S.removed U i j) l := rfl

#print axioms XuGap.Measured.Sea.Experiment
#print axioms XuGap.Measured.Sea.Experiment.μ
#print axioms XuGap.Measured.Sea.Experiment.prob
#print axioms XuGap.Measured.Sea.Experiment.support
#print axioms XuGap.Measured.Sea.Experiment.rest
#print axioms XuGap.Measured.Sea.Experiment.lineAt
#print axioms XuGap.Measured.Sea.Experiment.draw
#print axioms XuGap.Measured.Sea.Experiment.raw
#print axioms XuGap.Measured.Sea.Experiment.screen
#print axioms XuGap.Measured.Sea.Experiment.showAt
#print axioms XuGap.Measured.Sea.Experiment.show_eq
#print axioms XuGap.Measured.Sea.Experiment.raw_eq
#print axioms XuGap.Measured.Sea.Experiment.removed
#print axioms XuGap.Measured.Sea.Experiment.keep_full
#print axioms XuGap.Measured.Sea.Experiment.keep_low

end XuGap.Measured.Sea
