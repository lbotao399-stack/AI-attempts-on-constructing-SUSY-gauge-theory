import Recon.Stmt.Smooth

/-!
# The node `TimeCut` in smaller parts

The labels are first taken in the generating set `D.G`, where the reflection `reflW D.θ 0` of the notes is an involution. The reflected words then give a positive kernel, the shift in
time is symmetric for it, and `Contraction` bounds the derivatives.
-/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

section
variable {tr : Trajectory} (R : Renormalization tr) (D : Notes tr)

/-- **Node.** `Split.gram` for labels of the generating set, with the reflection of the notes. -/
def GramG : Prop :=
  ∀ (s : Selection R) (n : ℕ) (c : Fin n → ℂ) (F : Fin n → Wd), (∀ i, FieldNodes.Positive (F i) ∧ ∀ p ∈ F i, p.1 ∈ D.G) →
    0 ≤ (∑ a, ∑ b, star (c a) * c b * val s.S (reflW D.θ 0 (F a) ++ F b)).re ∧
      (∑ a, ∑ b, star (c a) * c b * val s.S (reflW D.θ 0 (F a) ++ F b)).im = 0

/-- **Node.** `LimitBdd` for compact sets with ordered times. -/
def LimitBox : Prop :=
  ∀ (s : Selection R) (k : ℕ) (V : Fin k → Label) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) →
    (∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x 0 < y 0) →
      ∃ (m : ℕ) (C : ℝ), ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → ‖s.S k V f‖ ≤ C * ∏ j, sn m (f j)

/-- **Node.** The limit is a smooth function of a small shift of the later part. -/
def CutSmooth : Prop :=
  ∀ (s : Selection R) (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f → ∀ (j : Fin k) (n : E4),
    ContDiffAt ℝ ∞ (fun t : ℝ => s.S k V (cut j (t • n) f)) 0

/-- **Node.** The derivatives in time between a reflected word and a word. The constant depends only on the order and the time. -/
def TimeKernel : Prop :=
  ∀ (l : ℕ) (t : ℝ), 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Selection R) (a b : Wd), FieldNodes.Positive a → FieldNodes.Positive b → (∀ p ∈ a, p.1 ∈ D.G) → (∀ p ∈ b, p.1 ∈ D.G) →
    ‖iteratedDeriv l (fun t : ℝ => val s.S (reflW D.θ 0 a ++ mv (t • e0) b)) t‖ ≤
      C * (√(val s.S (reflW D.θ 0 a ++ a)).re * √(val s.S (reflW D.θ 0 b ++ b)).re)

end

end Recon.Smooth
