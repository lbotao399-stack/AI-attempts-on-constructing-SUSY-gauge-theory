import ChargeLimit.GLJet

/-! Smooth rectangular matrix families in coordinates, sufficient for mixed scalar and vector products. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}

def Smooth (P : E → Mat A B) (x : E) :=
  ∀ a b, ContDiffAt ℝ ∞ (fun y => P y a b) x

namespace Smooth
variable {P Q : E → Mat A B} {T : E → Mat B D}

lemma const (M : Mat A B) : Smooth (fun _ => M) x := fun _ _ => contDiffAt_const

lemma add (f : Smooth P x) (g : Smooth Q x) : Smooth (fun y => P y + Q y) x :=
  fun a b => (f a b).add (g a b)

lemma sub (f : Smooth P x) (g : Smooth Q x) : Smooth (fun y => P y - Q y) x :=
  fun a b => (f a b).sub (g a b)

lemma neg (f : Smooth P x) : Smooth (fun y => -P y) x :=
  fun a b => (f a b).neg

lemma scale {F : E → ℂ} (f : Smooth P x) (g : ContDiffAt ℝ ∞ F x) :
    Smooth (fun y => F y • P y) x := fun a b => g.mul (f a b)

lemma adj (f : Smooth P x) : Smooth (fun y => (P y)ᴴ) x := by
  intro a b
  simp only [conjTranspose_apply]
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x (f b a)

lemma mul [Fintype B] (f : Smooth P x) (g : Smooth T x) : Smooth (fun y => P y * T y) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (f a k).mul (g k b)

lemma trace [Fintype A] {Z : E → Mat A A} (f : Smooth Z x) :
    ContDiffAt ℝ ∞ (fun y => (Z y).trace) x := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact ContDiffAt.sum fun k _ => f k k

end Smooth

end ChargeLimit.VectorLoop
