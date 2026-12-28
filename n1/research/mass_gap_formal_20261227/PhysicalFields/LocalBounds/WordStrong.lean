import LocalBounds.WordLimit
import LocalBounds.OddLocal
import LocalBounds.PairedTests

/-!
The same weighted operator parameter determines the time averages of
the word and its adjoint. Closed graph continuity upgrades weak testing
to norm convergence on every fixed input band, with no output cut.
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
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)


def Compose.vacPair (s : Sector D) (A : Ops D) : H × H :=
  ((A.act s.Ω:H),(A.dagger.act s.Ω:H))

theorem Compose.word_right (h : wholeBounds s W M n) (he : 0 ≤ e) (f : TimeTest) :
    Tendsto (fun j =>
      let A := lineOperator g pos (wordPoint h j) f 0
      (s.right he A,s.right he A.dagger)) atTop
      (𝓝 (let B := lineOperator g pos (limitPoint m h) f 0;
           (s.right he B,s.right he B.dagger))) := by
  let K := ((weightedMap g pos f (n+3)).restrictScalars ℝ)
  have hK : weakFamily K := weighted_weak g pos f (n+3)
  have hc := (column_cont s he hK).prodMk (column_cont s he (weak_star hK))
  refine ((hc.tendsto _).comp (word_table_limit m h)).congr' (Eventually.of_forall fun j => ?_)
  have eq : K (tableValue m (wordPoint h j) 0) = lineOperator g pos (wordPoint h j) f 0 :=
    table_read g pos (wordPoint h j) f 0
  exact congrArg (fun a : Ops D => (s.right he a,s.right he a.dagger)) eq

theorem Compose.pair_apply (s : Sector D) (he : 0 ≤ e) (A : Ops D) :
    (s.right he A s.Ω,s.right he A.dagger s.Ω) = vacPair s A := by
  change ((A.act (s.cut.core he s.Ω) : H),(A.dagger.act (s.cut.core he s.Ω):H)) = _
  rw [show s.cut.core he s.Ω = s.Ω from Subtype.ext (s.fix he)]
  rfl

theorem Compose.word_vacuum (h : wholeBounds s W M n) (f : TimeTest) :
    Tendsto (fun j => vacPair s (lineOperator g pos (wordPoint h j) f 0)) atTop
      (𝓝 (vacPair s (lineOperator g pos (limitPoint m h) f 0))) := by
  let L : (OpH) × (OpH) → H × H := fun p => (p.1 s.Ω,p.2 s.Ω)
  have hl : Continuous L := by unfold L; fun_prop
  have ht := (hl.tendsto _).comp (word_right g pos h zero_le_one f)
  rw [← pair_apply s zero_le_one (lineOperator g pos (limitPoint m h) f 0)]
  exact ht.congr' (Eventually.of_forall fun j =>
    pair_apply s zero_le_one (lineOperator g pos (wordPoint h j) f 0))

theorem Compose.point_pair (A : Point s) (b : ContDiffBump (0:ℝ)) :
    vacPair s (lineOperator g pos A (timeBump b) 0) =
      (localColumn g pos A b,localColumn g pos (oppositePoint A) b) := by
  have eq : Chart.conjugateTest (timeBump b) = timeBump b := by
    ext t
    rw [Chart.conjugate_value]
    exact Complex.conj_ofReal _
  have ha := Chart.pair (Chart.line 0) g pos (A:=A) (B:=oppositePoint A)
    (fun _ _ => rfl) (timeBump b)
  rw [eq] at ha
  exact Prod.ext rfl (congrArg (fun V : Module.End ℂ D => (V s.Ω:H))
    ((lineOperator g pos A (timeBump b) 0).pair.unique ha))

#print axioms XuGap.Compose.word_right
#print axioms XuGap.Compose.pair_apply
#print axioms XuGap.Compose.word_vacuum
#print axioms XuGap.Compose.point_pair
end XuGap
