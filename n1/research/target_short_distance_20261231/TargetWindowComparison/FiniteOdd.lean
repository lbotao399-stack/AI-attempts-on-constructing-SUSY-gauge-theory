import TargetWindowComparison.Power
import TargetShortDistance.Fermions

/-! The six pair readings and the four-field reading start on the same lattice. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {o' : Ops Label} {s : Scales} {T : Sequence} {Z : Rotation} {b : ℂ} {c : ℝ}

structure FiniteFour (T : Sequence) (o' : Ops Label) (s : Scales)
    (Z : Rotation) (b : ℂ) (c : ℝ) (p : ℕ) : Prop where
  all : FiniteTests T o' s 4 (odd4 idLabel (magneticRow Z) s p)
    (four (magneticK b) (spinK c) p)
  pairs : ∀ i k, i < k → FiniteTests T o' s 4 (odd2 idLabel (magneticRow Z) s p i k)
    (two (magneticK b) (spinK c) p i k)

theorem finite_defect (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (t : ∃ᶠ p in atTop, FiniteFour T o' s Z b c p) : WickClaim o G j := by
  have h := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  obtain ⟨p,q,r⟩ := (t.and_eventually (profile_defect (magnetic_axis b) (spin_axis c) hb h)).exists
  refine ⟨odd (magneticRow Z),fun n => tests s n (window p),_,_,only_odd _,
    fun n _ _ e => pack_sep s n (window_sep p e),?_,?_,r⟩
  · have S := q.all.settles L E H (fun n => ((windows p).packed s n).slab _)
    simp only [odd4,lift_ofFn] at S
    exact S
  intro i k e
  exact (q.pairs i k e).settles L E H fun n =>
    slab_two (pack_sep s n (window_sep p e)) ((window_bound p i).pack s n)
      ((window_bound p k).pack s n) _ _

end
end TargetReconstruction.ShortTest
