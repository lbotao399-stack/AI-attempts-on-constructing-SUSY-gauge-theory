import Paper.Flow
import YM.Extra.WILSON_STARTUP.Funds
import YM.Extra.WILSON_STARTUP.Labels
import YM.CF.Reef.Aqua

noncomputable section
namespace YM.CF.Py.Rate
open Function Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree
open Skye Scree
open scoped Topology ContDiff BigOperators Classical
open Cube SU Fock Lat Rush Paige Spire
open Ione
open YM.WilsonStartup

namespace SmoothScalarTop
variable {n : Side} (p : BudgetPoint) (clip : RG.Clip)
variable (cStar fStar : SU.E → ℝ)

/-- A real smooth trace extension: the identity-neighborhood logarithm times a
fixed cutoff supported strictly before its possible pole. -/
def logWindow (r s : ℝ) : ℝ :=
  expNegInvGlue (r/2-s) / (expNegInvGlue (r/2-s)+expNegInvGlue (s-r/4))
def traceLog (r s : ℝ) : ℝ :=
  -(logWindow r s) * s^2/(r^2*(r-s))

/-- Actual signed physical face -> native regular root and support. -/
def keyHub (i : Key (More n)) : Hub n :=
  ⟨(i.native,i.skin),i.native_mem⟩

/-- No numerical keep or gauge mask in this regular field. The literal native
numbE supplies its strict healthy guard. -/
def regScalar (b : ℂ) (X : Hub n) (V : Pane n) : ℂ :=
  ∑ i : Key (More n), if keyHub i=X then
    (share:ℂ) *
      (- b * (Design.bulk clip:ℂ) *
       (((i.accrual V+i.accrual (Reef.echo V))/2 : ℝ):ℂ)
       +(fStar (faceValue V i.positive):ℂ))
    else 0

/-- Retain the original true 2B component and an original nonempty inventory.
The outer clamp (rather than this local kernel) tests X minus D. -/
def live (X : Force n) (V : Pane n) : Prop :=
  Ac.Spark (pad p) X.val.2 ∧ X.val.1.val.2 = region p X.val.2 ∧
    X.val.2 ⊆ RG.flags p.threshold V

def forceScalar (b : ℂ) (X : Force n) (V : Pane n) : ℂ :=
  if live p X V then
    ((X.val.1.val.2.card : ℂ)⁻¹) *
    Complex.exp (- b * (charge clip p X.val.2 V:ℂ)) *
    ∏ q : Face (Per (More n)), if ¬Disjoint (touched q) X.val.2 then
      (cStar (faceValue V q):ℂ) else 1
  else 0

/-- Actual real and imaginary correction bank, in the author's Pair convention.
All ciphertext columns except the empty one are zero. -/
def pair (b : ℂ) : Pair (Corr n) :=
  ((fun X V => (regScalar clip fStar b X V).re • (1 : Cipher n),
    fun X U => (forceScalar p clip cStar b X U.1).re • (1 : Cipher n)),
   (fun X V => (regScalar clip fStar b X V).im • (1 : Cipher n),
    fun X U => (forceScalar p clip cStar b X U.1).im • (1 : Cipher n)))

theorem reg_entire (X : Hub n) (V : Pane n) :
    Differentiable ℂ (fun b => regScalar clip fStar b X V) := by
  unfold regScalar
  apply Differentiable.finset_sum
  intro i _
  split_ifs
  · fun_prop
  · fun_prop

theorem force_entire (X : Force n) (V : Pane n) :
    Differentiable ℂ (fun b => forceScalar p clip cStar b X V) := by
  unfold forceScalar
  split_ifs
  · fun_prop
  · fun_prop

/- Actual typed PressB/ForceB local and numeric fields are still required.
The original generic Branch uses this pair as start after admission. -/
end SmoothScalarTop
end YM.CF.Py.Rate
end
