import LocalBounds.SmoothSites
import XuGap.InnerMotion

/-!
# The same pair before Fourier testing

The two cut actions are genuine continuous commutators. The read of
a product compresses only on its outside. It uses the two complete
columns to prove bilinear continuity, without an intermediate cutoff.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def Compose.bareP (g : Generators m) (he : 0 ≤ e) (z : Z) :=
  onBrackets (fun i => s.right he (g.π i)) (rayWeights z)

def Compose.bareQ (q : Charges g φ) (he : 0 ≤ e) (z : Z) :=
  onBrackets (q.physical.cutBar q.cut he) (dottedWeights z)

theorem Compose.bare_translation (g : Generators m) (he : 0 < e) (z : Z) (X : Ops D) :
    cutWord s he.le (translationAction (generatorField g (direction z)) X) =
      bareP g he.le z (cutWord s he.le X) := by
  rw [translationAction,LinearMap.smul_apply,generatorField]
  rw [weighted_commutator (cutWord s he.le) X (fun i => g.π i)
    (fun i => (direction z i : ℂ)) Complex.I]
  change _ = partialSum g he.le (rayWeights z) (cutWord s he.le X)
  refine Finset.sum_congr rfl fun i _ => ?_
  have b := g.bracket he i X
  rw [Continuum.Generators.omega,dif_pos he] at b
  exact congrArg (fun A : Op H => rayWeights z i • A) b

theorem Compose.bare_charge (q : Charges g φ) (he : 0 ≤ e) (z : Z) (X : Ops D) :
    cutWord s he (rotatedAction (dottedField q z) false X) =
      bareQ q he z (cutWord s he X) := by
  rw [rotatedAction,LinearMap.smul_apply,dottedField]
  rw [weighted_commutator (cutWord s he) X (fun i => (q.Q i).dagger)
    (components (perp z)) descentPhase]
  change _ = dotted q he (dottedWeights z) (cutWord s he X)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun A : Op H => dottedWeights z i • A) (bar_bracket q he i X)

variable [CompleteSpace B]

theorem Compose.bare_paired (s : Sector D) (he : 0 ≤ e)
    {T : Ops D} {A C : ℝ → Ops D} {X : TestOrbit T A B} {Y : TestOrbit T C B}
    (hx : weakFamily X.field) (hy : weakFamily Y.field) :
    X.Paired Y (cutWord s he) := by
  let U : B →L[ℝ] Op H := ⟨_,column_cont s he (weak_star hx)⟩
  let V : B →L[ℝ] Op H := ⟨_,column_cont s he hy⟩
  let P := (ContinuousLinearMap.mul ℝ (Op H)).bilinearComp (realAdjoint.comp U) V
  refine ⟨P,?_⟩
  intro f k
  change ContinuousLinearMap.adjoint (s.rightStar he (X.field f)) * s.right he (Y.field k) =
    s.compress he (X.field f * Y.field k)
  rw [s.product]

theorem Compose.bare_tests (he : 0 ≤ e)
    {X Y : ℝ → physicalSite q z w} (hx : weakSite B v X) (hy : weakSite B v Y) :
    Nonempty (PairTests X Y v (cutWord s he) B) := by
  obtain ⟨⟨ax,ha⟩,⟨sx,hs⟩,_⟩ := hx
  obtain ⟨⟨ay,hb⟩,⟨sy,ht⟩,_⟩ := hy
  exact ⟨ax,ay,sx,sy,bare_paired s he ha ht,bare_paired s he hs hb⟩

def Compose.barePair (he : 0 < e)
    {X : ℝ → physicalSite q z w} (h : weakSite B v X) :
    SmearedPair (Ops D) B v (bareP g he.le z) (bareQ q he.le z) where
  Q := dottedField q z
  P := generatorField g (direction z)
  T := generatorField g (coordinates w)
  x := X
  y := X
  read := cutWord s he.le
  lift := cutWord s he.le
  tests := Classical.choice (bare_tests he.le h h)
  translate _ A _ := bare_translation g he z A
  charge _ A _ := bare_charge q he.le z A

#print axioms XuGap.Compose.bare_translation
#print axioms XuGap.Compose.bare_charge
#print axioms XuGap.Compose.bare_paired
#print axioms XuGap.Compose.bare_tests
end XuGap
