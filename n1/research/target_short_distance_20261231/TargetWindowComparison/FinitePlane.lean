import TargetWindowComparison.Read
import TargetWindowComparison.Star
import TargetWindowComparison.Bilinear

/-! Unmixed and reflected charged words in the native finite lattice correlation. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {o' : Ops Label} {s : Scales} {T : Sequence}

def labelPair (a : Running s) (p : ℕ) (r : IJ) (n : ℕ) : Word Label :=
  word (planeLabels idLabel a r n) (tests s n (Chart.pairChart.profile p))

def labelCross (o' : Ops Label) (a : Running s) (p : ℕ) (r t : IJ) (i : ℕ × ℕ) : Word Label :=
  word (cross o' (normalized a idLabel i.2 false) (normalized a idLabel i.2 true) r t)
    (echoTests (gap s 2 i.1 i.2) (pack s i.2 (hi p)) (pack s i.2 (lo p)))

theorem pair_order (a : Running s) (p : ℕ) (r : IJ) (n : ℕ) :
    Decreasing (labelPair a p r n) :=
  (((Chart.pair_layout p).packed s n).slab _).ordered

theorem cross_order (o' : Ops Label) (a : Running s) (p : ℕ) (r t : IJ) (i : ℕ × ℕ) :
    Decreasing (labelCross o' a p r t i) := by
  have he := echo_order (o := o') (physical_slab idLabel s p i.2) (gap_gt s 2 i.1 i.2)
  rw [physical,full,echo_pair] at he
  obtain ⟨_,lay⟩ := of_order he
  exact (lay.slab _).ordered

theorem pair_read (a : Running s) (p : ℕ) (r : IJ) (n : ℕ) :
    value G (liftWord j (labelPair a p r n)) = means G j a p n r := by
  rw [labelPair,lift_ofFn]
  have h : (fun i => j (planeLabels idLabel a r n i)) = planeLabels j a r n := by
    funext i
    fin_cases i <;> exact normalized_map a j n _ _
  rw [h]
  rfl

theorem cross_read (L : TargetLabels o o' j) (a : Running s) (p : ℕ) (r t : IJ)
    (i : ℕ × ℕ) :
    value G (liftWord j (labelCross o' a p r t i)) = doubles o G j a p i.1 i.2 r t := by
  have he (u : Bool) : j ∘ normalized a idLabel i.2 u = normalized a j i.2 u :=
    funext fun _ => normalized_map a j _ _ _
  rw [labelCross,lift_ofFn,cross_map L,he,he]
  rfl

structure FinitePlane (T : Sequence) (o' : Ops Label) (a : Running s) (p : ℕ)
    (A : Array2) : Prop where
  one : ∀ r, Reads T atTop (labelPair a p r) (A r)
  two : ∀ r t, Reads T stages (labelCross o' a p r t) (separate A r t)

end
end TargetReconstruction.ShortTest
