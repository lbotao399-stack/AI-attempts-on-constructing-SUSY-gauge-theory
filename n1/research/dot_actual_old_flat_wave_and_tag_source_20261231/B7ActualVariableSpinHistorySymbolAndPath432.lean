import ActualOccupiedRegularBandSymbolAndPath432

/-!
Actual original variable spin history (Spin history 74bd2922..., (1)-(6)).
The retained hard target starts at spin width one: no hard2 fermion
blocking. The actual ordinary steps below are precisely the already
registered ordinary gauge-step data; the spin smoothing exponent is J-1.
The fixed measured/smooth=4 source remains separate.
Source-only definitions and origin algebra, not an analytic estimate/replay.
-/

noncomputable section
namespace Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.OriginalOccupiedBandBilinearPole851
  XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped Matrix BigOperators

/-- The OLD microscopic gauge history starts with the Wilson
diagonal covariance 1/Δ, unlike existing actualHardTwoPoleSplit.
Both use the same actual ordinary-step recursion and the same list.
-/
def actualOldWilsonPoleSplit : ActualDiagonalPoleSplit where
  s := histDelta
  b _ := 1
  a _ _ := 1
  rem _ _ := 0

theorem actualOldWilsonPoleNormalized :
    PoleNormalizedAtZero actualOldWilsonPoleSplit := by
  constructor
  · simp [actualOldWilsonPoleSplit, histDelta, histQ, histQstar]
  · rfl
  · intro i
    rfl

/-- For the old ordinary history (fine to coarse). The new doubled
target retains its own existing actualDiagonalHistory with hard initial
pole split. No equality of the two finite histories is asserted. -/
def actualOldDiagonalHistory
    (steps : List ActualOrdinaryHistoryStep) : ActualDiagonalPoleSplit :=
  steps.foldl actualOrdinaryPoleStep actualOldWilsonPoleSplit

theorem actualOldDiagonalHistoryNormalized
    (steps : List ActualOrdinaryHistoryStep) :
    PoleNormalizedAtZero (actualOldDiagonalHistory steps) :=
  actualOrdinaryFoldNormalized steps actualOldWilsonPoleSplit
    actualOldWilsonPoleNormalized

theorem actualOldRegularHAtZero
    (steps : List ActualOrdinaryHistoryStep) :
    actualRegularHsymbol (actualOldDiagonalHistory steps) 0 = 1 :=
  actualRegularHAtZero _ (actualOldDiagonalHistoryNormalized steps)

/-- The order is COARSE to FINE, unlike the fine-to-coarse
actualDiagonalHistory fold. -/
def actualSpinWidth : List ActualOrdinaryHistoryStep → ℕ
  | [] => 1
  | step :: tail => step.L * actualSpinWidth tail

theorem actualSpinWidth_pos (steps : List ActualOrdinaryHistoryStep) :
    0 < actualSpinWidth steps := by
  induction steps with
  | nil => simp [actualSpinWidth]
  | cons step tail ih =>
      exact Nat.mul_pos step.hL ih

/-- Same true widths, and actual exponent J-1 at EVERY step.
The finer accumulated width multiplies the true fine momentum. -/
def actualSpinHistoryFilter : List ActualOrdinaryHistoryStep → HistMomentum → ℂ
  | [], _ => 1
  | step :: tail, q =>
      histBox step.L (fun i => (actualSpinWidth tail : ℂ) * q i) ^
        (step.J - 1) * actualSpinHistoryFilter tail q

theorem actualSpinHistoryFilter_zero
    (steps : List ActualOrdinaryHistoryStep) :
    actualSpinHistoryFilter steps 0 = 1 := by
  induction steps with
  | nil => rfl
  | cons step tail ih =>
      have hq : (fun i : Fin 4 =>
          (actualSpinWidth tail : ℂ) * (0 : HistMomentum) i) = 0 := by
        funext i
        simp
      simp [actualSpinHistoryFilter, hq, histBox_zero step.L step.hL, ih]

/-- Adapter for the SAME ordinary gauge fold list. Hard-two is not
an actualOrdinaryHistoryStep and is not included here. -/
def actualSpinStepsFromOrdinaryFold
    (steps : List ActualOrdinaryHistoryStep) : List ActualOrdinaryHistoryStep :=
  steps.reverse

def actualVariableSpinNonprincipal
    (steps : List ActualOrdinaryHistoryStep) (p : HistMomentum) :
    Fin 4 → ℂ := fun i =>
  let M := actualSpinWidth steps
  ∑ r ∈ Finset.univ.erase (histPrincipalAlias M (actualSpinWidth_pos steps)),
    let q := histAliasMomentum M p r
    (actualSpinHistoryFilter steps q)^2 * Complex.sin (q i) /
      ((M : ℂ) * (actualBandOmega q + actualBandK q))

/-- M theta_M is exactly ONE for this auxiliary smooth history. -/
def actualVariableSpinA
    (steps : List ActualOrdinaryHistoryStep) (p : HistMomentum) : ℂ :=
  (actualSpinHistoryFilter steps (histScale (actualSpinWidth steps) p))^2

def actualVariableSpinH
    (steps : List ActualOrdinaryHistoryStep) (p : HistMomentum) : ℂ :=
  denominator (actualBandD (actualSpinWidth steps) p)
    (actualVariableSpinA steps p) (actualBandW (actualSpinWidth steps) p)
    (actualVariableSpinNonprincipal steps p) (actualBandd (actualSpinWidth steps) p)

def actualVariableSpinNum
    (steps : List ActualOrdinaryHistoryStep) (p : HistMomentum) : Fin 4 → ℂ :=
  numerator (actualBandD (actualSpinWidth steps) p)
    (actualVariableSpinA steps p) (actualVariableSpinNonprincipal steps p)
    (actualBandd (actualSpinWidth steps) p)

/-- Literal variable regular involution, before covariant positive
projection. The same true donor spin convention. -/
def actualVariableSpinSymbol
    (steps : List ActualOrdinaryHistoryStep) (p : HistMomentum) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let f := actualBandD (actualSpinWidth steps) p / actualVariableSpinH steps p
  let u := fun i => actualVariableSpinNum steps p i / actualVariableSpinH steps p
  Paper.gammaFive * ((2*f - 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (2*Complex.I) • ∑ i, u i • Paper.gamma i)

theorem actualVariableSpinOriginScalars
    (steps : List ActualOrdinaryHistoryStep)
    (hD : actualBandD (actualSpinWidth steps) 0 = 0)
    (hd : actualBandd (actualSpinWidth steps) 0 = (fun _ => 0))
    (hW : actualBandW (actualSpinWidth steps) 0 = 2) :
    actualVariableSpinH steps 0 = 2 ∧
    actualVariableSpinNum steps 0 = (fun _ => 0) := by
  have hq : histScale (actualSpinWidth steps) 0 = 0 := by
    funext i
    simp [histScale]
  have hA : actualVariableSpinA steps 0 = 1 := by
    simp [actualVariableSpinA, hq, actualSpinHistoryFilter_zero]
  have ho := originalBandAtOrigin (K := ℂ) (1 : ℂ)
    (actualVariableSpinNonprincipal steps 0)
  constructor
  · simpa [actualVariableSpinH, hD, hd, hW, hA] using ho.1
  · simpa [actualVariableSpinNum, hD, hd, hA] using ho.2

/-- Pole-regularized origin reduction on the genuine variable history.
The elementary Wilson scalar evaluations at zero are explicit premises
here, not the uniform H separation theorem. -/
theorem actualVariableSpinOrigin
    (steps : List ActualOrdinaryHistoryStep)
    (hD : actualBandD (actualSpinWidth steps) 0 = 0)
    (hd : actualBandd (actualSpinWidth steps) 0 = (fun _ => 0))
    (hW : actualBandW (actualSpinWidth steps) 0 = 2) :
    actualVariableSpinSymbol steps 0 = -Paper.gammaFive := by
  have h := actualVariableSpinOriginScalars steps hD hd hW
  simp [actualVariableSpinSymbol, hD, h.1, h.2]

/-- At the actual zero momentum, the elementary Wilson factors close
the previous scalar premises; no nonprincipal graph tangent is needed. -/
theorem actualVariableSpinOrigin_exact
    (steps : List ActualOrdinaryHistoryStep) :
    actualVariableSpinSymbol steps 0 = -Paper.gammaFive := by
  let M := actualSpinWidth steps
  have hq : histScale M 0 = 0 := by
    funext i
    simp [histScale]
  have hK : actualBandK (0 : HistMomentum) = -1 := by
    simp [actualBandK]
  have hΩ : actualBandOmega (0 : HistMomentum) = 1 := by
    simp [actualBandOmega, hK]
  have hD : actualBandD M 0 = 0 := by
    simp [actualBandD, hq, hK, hΩ]
  have hd : actualBandd M 0 = (fun _ => 0) := by
    funext i
    simp [actualBandd, hq]
  have hW : actualBandW M 0 = 2 := by
    simp [actualBandW, hq, hK, hΩ]
  exact actualVariableSpinOrigin steps hD hd hW

/-- Same signed COVER Fourier integral as the fixed-kind source,
now with the full actual variable finite history. -/
def actualVariableSpinFourier
    (steps : List ActualOrdinaryHistoryStep) (z : LiftVector)
    (a b : Fin 4) : ℂ :=
  ((1 / (2 * Real.pi)^4 : ℝ) : ℂ) *
    ∫ p in physicalMomentumBox, Complex.exp (-Complex.I * (dotLift p z : ℂ)) *
      actualVariableSpinSymbol steps (fun i => (p i : ℂ)) a b

variable {N : ℕ+}

/-- Same true coordinate-order route, AP crossing, adjoint transport,
and full path coefficient on the actual retained spin lattice. -/
def actualVariableSpinPathCoeff
    (steps : List ActualOrdinaryHistoryStep)
    (U : Paper.GaugeField N) (cut : Paper.Lattice N)
    (x y : Paper.Component N) (p : ActualOccupiedFourierPath) : ℂ :=
  let route := actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route = y.1 then
    actualVariableSpinFourier steps p.1 x.2.1 y.2.1 / 24 *
      actualOccupiedPaperAP cut x.1 route *
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route) x.2.2 y.2.2
  else 0

/-- Genuine finite partial sum of the SAME variable-history
covariant involution, not yet the positive spectral projection. -/
def actualVariableSpinFinitePaths
    (steps : List ActualOrdinaryHistoryStep)
    (U : Paper.GaugeField N) (cut : Paper.Lattice N) (R : ℕ) (a : ℝ) :
    OriginalActualCompletePathMatrix948.PathMatrix (Paper.Component N) (Paper.Component N) where
  Path _ _ := (Fin 4 → Fin (2*R+1)) × Equiv.Perm (Fin 4)
  finite _ _ := inferInstance
  coef x y p :=
    actualVariableSpinPathCoeff steps U cut x y (boundedLiftVector R p.1, p.2)
  weight _ _ p :=
    Real.exp (a * (actualOccupiedOrderedRoute (boundedLiftVector R p.1) p.2).length)
  weight_nonneg _ _ _ := (Real.exp_pos _).le

/-- Actual path-bank client takes the SAME fine-to-coarse ordinary
gauge fold list, not an independently chosen spin history. -/
def actualVariableSpinPathsFromOrdinaryFold
    (steps : List ActualOrdinaryHistoryStep)
    (U : Paper.GaugeField N) (cut : Paper.Lattice N) (R : ℕ) (a : ℝ) :
    OriginalActualCompletePathMatrix948.PathMatrix (Paper.Component N) (Paper.Component N) :=
  actualVariableSpinFinitePaths (actualSpinStepsFromOrdinaryFold steps) U cut R a

/-- Both deterministic old reference symbols read the SAME actual
ordinary history. This is a source object, not interacting data. -/
def actualOldSharedHistoryFreeSymbols (steps : List ActualOrdinaryHistoryStep) :
    ActualDiagonalPoleSplit ×
      (HistMomentum → Matrix (Fin 4) (Fin 4) ℂ) :=
  (actualOldDiagonalHistory steps,
    actualVariableSpinSymbol (actualSpinStepsFromOrdinaryFold steps))

end Step17Source.Occupied.Marked.VariableHistory
#print axioms Step17Source.Occupied.Marked.VariableHistory.actualSpinWidth_pos
#print axioms Step17Source.Occupied.Marked.VariableHistory.actualSpinHistoryFilter_zero
#print axioms Step17Source.Occupied.Marked.VariableHistory.actualVariableSpinOriginScalars
#print axioms Step17Source.Occupied.Marked.VariableHistory.actualVariableSpinOrigin

#print axioms Step17Source.Occupied.Marked.VariableHistory.actualVariableSpinOrigin_exact

#print axioms Step17Source.Occupied.Marked.VariableHistory.actualOldDiagonalHistoryNormalized
#print axioms Step17Source.Occupied.Marked.VariableHistory.actualOldRegularHAtZero
