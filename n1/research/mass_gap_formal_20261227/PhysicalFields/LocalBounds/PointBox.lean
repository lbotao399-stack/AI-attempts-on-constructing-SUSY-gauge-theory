import LocalBounds.RightBand
import LocalBounds.BothFlows

/-!
# The odd point bound on a spatial momentum box

The time-convolved polynomial supplies the two actual right columns.
Removing the same time kernel on the exterior band gives a bound for
the unsmeared point compression in operator norm.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {V Λ : Type*} [AddCommGroup V] [Module ℝ V] {t : Tests V}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {b : ContDiffBump (0:ℝ)} {a c : Λ} {x y : Spacetime} {R : ℝ}
    {L : Spatial →L[ℝ] Spacetime}
variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Spectral.Model H η}

def Compose.spatialWord (m : Motion s) (e : ℝ) (L : Spatial →L[ℝ] Spacetime)
    (U : OpH) (x : Spatial) : OpH := (m.tr e).orbit U (L x)

theorem Compose.spatial_word_cont (m : Motion s) (e : ℝ) (L : Spatial →L[ℝ] Spacetime)
    (U : OpH) : Continuous (spatialWord m e L U) :=
  ((m.tr e).differentiable U).continuous.comp L.continuous

def Compose.boxRead (m : Motion s) (e : ℝ) (L : Spatial →L[ℝ] Spacetime)
    (U : OpH) (f : 𝓢(Spatial, ℂ)) (d : Fin 3 → ℝ) (p : Spatial) :=
  ∫ x, boxKernel f d p x • spatialWord m e L U x

def Compose.boxCost (s : Sector D) (he : 0 ≤ e) (A : Ops D) (R : ℝ) (f : 𝓢(Spatial, ℂ)) : ℝ :=
  2 * oddConstant (R+R) ‖s.right he A‖ ‖s.right he A.dagger‖ f

theorem Compose.point_box (B : Spectral.Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (loc : F.Local g pos t) (he : 0 < e) (hL : spatialAxes L)
    (P : Point s) (b : ContDiffBump (0:ℝ)) (hs : 4*e*b.rOut ≤ 1)
    (ha : LinePoly F g pos (diamond 0 R) true (lineOperator g pos P (timeBump b) 0))
    (f : 𝓢(Spatial, ℂ)) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) (p : Spatial) :
    ‖boxRead m e L (P.block e) f d p‖ ≤
      boxCost s he.le (lineOperator g pos P (timeBump b) 0) R f * Real.sqrt (d 0 * d 1 * d 2) := by
  let A := lineOperator g pos P (timeBump b) 0
  let U := rightBand m he.le _ L A (polynomial_columns g pos loc he.le hL ha)
  refine U.remove (spatial_word_cont m e L (P.block e))
    (fun x => (m.tr e).bound (P.block e) (L x)) (s.P e) (s.cut.contract e he.le)
    (B.flow he.le) (reverseFlow (B.flow he.le)) b hs ?_ f hd p
  intro x
  change s.compress he.le (translateOp m (L x) (lineOperator g pos P (timeBump b) 0)) = _
  rw [shift_line,zero_add]
  exact point_both_flow g pos B action he P b _

theorem Compose.odd_box (B : Spectral.Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (loc : F.Local g pos t) (ha : F.parity a = true)
    (f : 𝓢(Spatial, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, spatialAxes L → ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) →
      ∀ p, ‖boxRead m 1 L ((F.point a).block 1) f d p‖ ≤ C * Real.sqrt (d 0 * d 1 * d 2) := by
  let A := lineOperator g pos (F.point a) (timeBump outerTime) 0
  have h : LinePoly F g pos (diamond 0 outerTime.rOut) true A := by
    rw [← ha]
    exact .read a _ _ (bump_diamond _ _)
  refine ⟨boxCost s (e:=1) zero_le_one A outerTime.rOut f,?_,?_⟩
  · unfold boxCost oddConstant
    positivity
  intro L hL d hd p
  exact point_box g pos B action loc zero_lt_one hL _ _
    (by norm_num [outerTime]) h f hd p

#print axioms XuGap.Compose.spatial_word_cont
#print axioms XuGap.Compose.point_box
#print axioms XuGap.Compose.odd_box
end XuGap
