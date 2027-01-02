import ActualCorrectedOriginalGaugeScheduleJan02
import ActualCorrectedOriginalGaugeScheduleJan02

/-! Original VARIABLE finer-depth smoothing schedule. One D,
nondecreasing powers of three L(J), actual local before-L cap
at every incoming index. The fixed finite-J plan is used only
as a local proof adapter for each actual current stage,
not a requirement that the finer history has constant L.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open XuGap XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
open Set MeasureTheory

/-- Include all finite extra original pre-ratio lower bounds
provided by the genuine neighboring graph/loop/cover choices.
The concrete gauge C3 and fine plateau thresholds follow below,
not assumed as such an extra. -/
def actualCorrectedVariableRequiredRealJan02
    (J : ℕ) (κmin D δ Kt : ℝ) (extra : ℕ → ℕ) : ℝ :=
  max (1+8*Kt*actualCorrectedBeforeLFiniteCapJan02 J κmin D/δ)
    (max (actualOldNativeC3CommonBlockSquareThreshold432 J κmin D) (extra J:ℝ))

def actualCorrectedVariableRequiredNatJan02
    (J : ℕ) (κmin D δ Kt : ℝ) (extra : ℕ → ℕ) : ℕ :=
  Classical.choose (exists_nat_gt (actualCorrectedVariableRequiredRealJan02 J κmin D δ Kt extra))

/-- All exponents are multiples of the user's/original permitted
fixed positive multiple q, and increasing with incoming index.
No dependence on yet-unselected next higher ratio. -/
def actualCorrectedVariableExponentJan02
    (q : ℕ) (κmin D δ Kt : ℝ) (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => q*(actualCorrectedVariableRequiredNatJan02 0 κmin D δ Kt extra+1)
  | j+1 => actualCorrectedVariableExponentJan02 q κmin D δ Kt extra j +
      q*(actualCorrectedVariableRequiredNatJan02 (j+1) κmin D δ Kt extra+1)

def actualCorrectedVariableRatioJan02
    (q : ℕ) (κmin D δ Kt : ℝ) (extra : ℕ → ℕ) (J : ℕ) : ℕ :=
  3^(actualCorrectedVariableExponentJan02 q κmin D δ Kt extra J)

/-- The original universal D stays fixed across all indices.
At each incoming J, a fixed-J local plan with that stage's L
is the concrete finite-threshold adapter; historical L may vary. -/
structure ActualCorrectedVariableGaugePlanJan02
    (κmin δ Kt : ℝ) (extra : ℕ → ℕ) where
  D : ℝ
  Dpos : 0<D
  hDen : ∀ ε : ℤ, ε=1 ∨ ε= -1 → ∀ a : Fin 4, ∀ p : HistMomentum, ‖p‖≤6 →
    ‖(((ε:ℂ)*Complex.I*(∫ t in (0:ℝ)..1,
      Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D
  exponent : ℕ → ℕ
  exponentPos : ∀ J,0<exponent J
  exponentMonotone : Monotone exponent
  hExtra : ∀ J, extra J≤3^exponent J
  hBlock : ∀ J K,K≤J →
    actualOldNativeC3BlockSquareThreshold432 K κmin D≤((3^exponent J:ℕ):ℝ)^2
  hPlateau : ∀ J j k,j≤J → k≤j →
    actualCorrectedBeforeLFinePlateauCapJan02 j k κmin D*Kt/
      ((3^exponent J:ℕ):ℝ)^2<δ/8

def ActualCorrectedVariableGaugePlanJan02.ratio {κmin δ Kt : ℝ} {extra : ℕ → ℕ}
    (P : ActualCorrectedVariableGaugePlanJan02 κmin δ Kt extra) (J : ℕ) : ℕ :=
  3^P.exponent J

/-- True local plan uses the SAME D and selected L(J). Its finite
Jmax=J does not restrict any earlier history's L. -/
def ActualCorrectedVariableGaugePlanJan02.local {κmin δ Kt : ℝ} {extra : ℕ → ℕ}
    (P : ActualCorrectedVariableGaugePlanJan02 κmin δ Kt extra) (J : ℕ)
    (hOdd : P.ratio J % 2=1) (hL : 3≤P.ratio J) :
    ActualCorrectedOriginalGaugeScheduleJan02 J κmin δ Kt where
  D := P.D
  Dpos := P.Dpos
  hDen := P.hDen
  L := P.ratio J
  hOdd := hOdd
  hL := hL
  hBlock := P.hBlock J
  hFinePlateau := P.hPlateau J

end Step17Source.Occupied.Marked
