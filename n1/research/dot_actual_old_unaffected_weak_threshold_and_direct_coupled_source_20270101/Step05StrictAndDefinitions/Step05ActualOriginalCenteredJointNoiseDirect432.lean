import ActualOldNativeRawTaggedPredictorCore432
import ActualOldFrameExpGroupCore432
import Step05ActualRawTopDirectPhysicalTaylor432

/-! Direct actual ordinary primary centered joint group penalty.
The same exact minimal rooted frame and normalized connector
rawPredictor432 on original shared geometry are used. Center
is determined by the literal weighted logarithmic zero
condition of primary §9.3, using the SAME ordered J-fold
site samples. No independently supplied numerical Q or
missing old NoiseJet/F coefficients. Total extension elsewhere
is not a protected derivative source. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

/-- Literal original shared sample of site y, read from the
actual axis-zero left connector decoder. For the original
ordinary box geometry the same site member is used at every
adjacent bond endpoint (true registered shared-site receipt). -/
def rawTopOriginalCenterSample432(y:Site m)(d:Fin JN→Box):Patch:=
  G.sampleLeft (y,0) (G.decode (y,0) d)

/-- Literal compact log coordinate expression from actualOldCompactLogVector432.
This dependency-safe fresh name avoids coimporting the older extracted
compact minimizer module that duplicates totalCost. Same angle and
native iPauli coordinates, not a different chart. -/
def rawTopOriginalCompactLog432(u:SU2):Fin 3→ℝ:=
  fun c=>(angle u/Real.sin (angle u))*
    (![ (fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im ]:Fin 3→ℝ) c

def rawTopOriginalCenterCondition432(rad:ℝ)(U:Config n)(y:Site m)(c:SU2):Prop:=
  chord c<rad ∧
  (∀d:Fin JN→Box,chord (c*rawRootedMin432 G U y
    (rawTopOriginalCenterSample432 G y d))<2) ∧
  ∀a:Fin 3,(∑d:Fin JN→Box,
    rawTopOriginalCompactLog432 (c*rawRootedMin432 G U y
      (rawTopOriginalCenterSample432 G y d)) a)=0

/-- The unique original small centered-frame root. The same
actual protected analytic uniqueness theorem of §9.3 must
supply existence/uniqueness on the chosen open small chart.
No fallback branch is differentiated. Sum=0 is equivalent
to the normalized uniform J-fold mean because mass>0. -/
def rawTopOriginalCenter432(rad:ℝ)(U:Config n)(y:Site m):SU2:=by
  classical
  exact if h:∃!c:SU2,rawTopOriginalCenterCondition432 G rad U y c
    then Classical.choose h.exists else 1

theorem rawTopOriginalCenter_spec432(rad:ℝ)(U:Config n)(y:Site m)
    (h:∃!c:SU2,rawTopOriginalCenterCondition432 G rad U y c):
    rawTopOriginalCenterCondition432 G rad U y (rawTopOriginalCenter432 G rad U y):=by
  unfold rawTopOriginalCenter432
  rw [dif_pos h]
  exact Classical.choose_spec h.exists

def rawTopOriginalCenteredBond432(rad:ℝ)(U:Config n)
    (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)(e:Link m):SU2:=
  rawTopOriginalCenter432 G rad U e.1*
    rawPredictor432 G U a b hδ e*
    (rawTopOriginalCenter432 G rad U (advance e.1 e.2))⁻¹

/-- The literal primary five-factor joint output physical bond
with centered auxiliary frame coordinates, exactly
PhiHat_y c_y Q_b c_z^-1 PhiHat_z^-1. -/
def rawTopOriginalJointBond432(rad:ℝ)(U:Config n)
    (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (PhiHat:Site m→SU2)(e:Link m):SU2:=
  PhiHat e.1*rawTopOriginalCenteredBond432 G rad U a b hδ e*
    (PhiHat (advance e.1 e.2))⁻¹

def rawTopOriginalPotentialGroup432 {k:ℕ}[NeZero k]
    (A:RawTopPhysicalPotential432 k)(s:ℝ):Config k:=
  fun e=>actualFrameExpGroup (fun c=>s*A e c)

def rawTopOriginalFrameGroup432(χ:Site m→Fin 3→ℝ)(s:ℝ):Site m→SU2:=
  fun y=>actualFrameExpGroup (fun c=>s*χ y c)

/-- Direct compact Wilson penalty on the actual original
relative group bond. The trace expression is chord² (actual
SU2 positive trace deficit), so this avoids differentiating
the norm itself at the identity. One physical κ/2. -/
def rawTopOriginalJointNoiseScalar432(κ rad:ℝ)
    (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (A:RawTopPhysicalPotential432 n)(χ:Site m→Fin 3→ℝ)
    (B:RawTopPhysicalPotential432 m)(s:ℝ):ℝ:=
  let U:=rawTopOriginalPotentialGroup432 A s
  let Phi:=rawTopOriginalFrameGroup432 χ s
  let V:=rawTopOriginalPotentialGroup432 B s
  (κ/2)*∑e:Link m,
    (2-traceReal (fundamental (V e*
      (rawTopOriginalJointBond432 G rad U a b hδ Phi e)⁻¹)))

/-- Ordinary degree-k Taylor coefficient of the literal
physical penalty germ, not a guessed BCH noise jet. Smooth
protected original branch must be registered (no Borel
derivative assertion). -/
def rawTopOriginalJointNoiseCoeff432(κ rad:ℝ)
    (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
    (A:RawTopPhysicalPotential432 n)(χ:Site m→Fin 3→ℝ)
    (B:RawTopPhysicalPotential432 m)(k:ℕ):ℝ:=
  (iteratedFDeriv ℝ k (rawTopOriginalJointNoiseScalar432 G κ rad a b hδ A χ B) 0
      (fun _=>1))/(Nat.factorial k:ℝ)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalCenter_spec432
