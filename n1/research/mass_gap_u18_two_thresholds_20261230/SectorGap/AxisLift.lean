import SectorGap.AxisEntry
import LatticeDag.Ring

/-!
# Time-axis entries in the reconstructed theory

The ordered kernel is the value of the continuation for the same
labels. The chiral constant is thus an identity on the whole positive
axis, before multiplication by the vanishing normalization.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Ring

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

def lift (B : Built S G o M) (k : ℕ) (V : Fin k → M.T.L) :=
  M.W k (fun j => sec M B.onto (V j))

theorem lift_cont (B : Built S G o M) (k) (V) : Continues M.T V (lift B k V) := by
  have h := B.continues k (fun j => sec M B.onto (V j))
  simp only [read_sec] at h
  exact h

theorem lift_value (B : Built S G o M) {x y : ℝ} (h : x < y) (V : Fin 2 → M.T.L) :
    lift B 2 V (euclid (axis x y)) = kernelOf G M B.onto 2 (axis x y) V :=
  B.value 2 _ _ (axis_order h)

theorem chiral_entry (B : Built S G o M) {ξ : ℂ} (p : TwoPoint M.T ξ)
    {d : ℝ} (hd : 0 < d) :
    entry (kernelOf G M B.onto) d M.T.φ M.T.φ = ξ := by
  obtain ⟨W,h,e⟩ := p
  rw [entry, ← lift_value B hd, continues_unique_euclid (lift_cont B 2 _) h (axis_order hd)]
  exact e _ _ (axis_order hd 0 1 (by decide))

theorem centered_value (B : Built S G o M)
    (cl : Clauses M.T (kernelOf G M B.onto)) {d : ℝ} (hd : 0 < d)
    (V W : M.T.L) : lift B 2 ![V,W] (euclid (axis (-(d/2)) (d/2))) =
      entry (kernelOf G M B.onto) d V W := by
  have h : -(d / 2) < d / 2 := by linarith
  have z : (fun j => axis (-(d/2)) (d/2) j + timePoint (d/2)) = axis 0 d := by
    funext j
    ext i
    fin_cases j <;> by_cases e : i = 0 <;>
      simp [axis, timePoint, EuclideanSpace.single_apply, e]
  rw [lift_value B h,entry,← z]
  exact (cl.trans _ _ _ _ (apart h)).symm

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.lift_cont
#print axioms SectorGap.AxisTest.lift_value
#print axioms SectorGap.AxisTest.chiral_entry
#print axioms SectorGap.AxisTest.centered_value
