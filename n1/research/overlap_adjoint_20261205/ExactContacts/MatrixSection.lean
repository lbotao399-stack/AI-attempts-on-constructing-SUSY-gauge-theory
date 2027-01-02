import ExactContacts.RationalSection

/-!
# Ordered products and stars of fundamental matrices along a trial
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def Plane (D : ℝ → ℝ) (d : ℕ) (A : ℝ → Mat2) :=
  ∀ i j, Section D d fun t => A t i j

namespace Plane
variable {D : ℝ → ℝ} {A B : ℝ → Mat2}

theorem const (h : Quadratic D) (d : ℕ) (M : Mat2) :
    Plane D d fun _ => M := fun i j => Section.const h d (M i j)

theorem mul (a : Plane D d A) (b : Plane D k B) :
    Plane D (d+k) fun t => A t * B t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Section.sum _ (fun l t => A t i l * B t l j) (fun l _ => (a i l).mul (b l j))

theorem left (a : Plane D d A) (h : Quadratic D) (M : Mat2) :
    Plane D d fun t => M * A t := by
  simpa only [zero_add] using (const h 0 M).mul a

theorem right (a : Plane D d A) (h : Quadratic D) (M : Mat2) :
    Plane D d fun t => A t * M := a.mul (const h 0 M)

theorem starred (a : Plane D d A) : Plane D d fun t => star (A t) := by
  intro i j
  simp only [Matrix.star_apply,Complex.star_def]
  exact (a j i).conjugate

theorem sub (a : Plane D d A) (b : Plane D d B) :
    Plane D d fun t => A t - B t := fun i j => (a i j).sub (b i j)

theorem scale (a : Plane D d A) (z : ℂ) : Plane D d fun t => z • A t :=
  fun i j => (a i j).scale z

theorem trace (a : Plane D d A) : Section D d fun t => (traceReal (A t):ℂ) := by
  apply Section.re
  exact Section.sum _ (fun i t => A t i i) (fun i _ => a i i)

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ → Mat2) (h : ∀ i ∈ s, Plane D d (f i)) :
    Plane D d (fun t => ∑ i ∈ s, f i t) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact Section.sum s (fun l t => f l t i j) (fun l y => h l y i j)

end Plane

def Curve (D : ℝ → ℝ) (V : ℝ → Config n) :=
  ∀ l, Plane D 1 fun t => fundamental (V t l)

end ExactContacts.Fluctuation
