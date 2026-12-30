import FdSharpJoint
import FdSharpDecay
import FdSharpOrbit

/-!
# Absolute convergence and the two-sided estimate after time smearing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point
variable {A S : MatrixForm T}

theorem slice_continuous (q : TraceZero A) {V : T.L} {N m : ℕ}
    (b : Bilateral T A V N m) (f : Test) (v w : T.U.smooth) :
    Continuous (realSlice A V f v w) := by
  obtain ⟨C,P,c,k⟩ := trace_decay q b
  have u (t : ℝ) (x y : T.U.smooth) :
      ‖A V (tr (-clock t) f) x y‖ ≤ C * sn P f *
        ‖(T.U.energy N x : T.H)‖ * ‖(T.U.energy m y : T.H)‖ := by
    refine (k t f x y).trans ?_
    have j : 0 ≤ sn P f := apply_nonneg _ _
    gcongr
    exact mul_le_of_le_one_left c (decay_le t)
  apply continuous_iff_continuousAt.mpr
  intro t
  exact form_limit (fun s => A V (tr (-clock s) f)) N m _ u
    ((moved_cont v N).tendsto t) ((moved_cont w m).tendsto t)
    ((profile_cont b f _ _).tendsto t)

theorem slice_decay (q : TraceZero A) {V : T.L} {N m : ℕ}
    (b : Bilateral T A V N m) :
    ∃ (C : ℝ) (P : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f v w t,
      ‖realSlice A V f v w t‖ ≤ decayTime t * C * sn P f *
        ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖ := by
  obtain ⟨C,P,c,k⟩ := trace_decay q b
  refine ⟨C,P,c,fun f v w t => ?_⟩
  simpa only [realSlice,moved_norm] using
    k t f (T.U.move (-clock t) v) (T.U.move (-clock t) w)

theorem slice_integrable (q : TraceZero A) (b : SharpBound A)
    (V : T.L) (f : Test) (v w : T.U.smooth) : Integrable (realSlice A V f v w) := by
  obtain ⟨N,m,j⟩ := b V
  obtain ⟨C,P,-,k⟩ := slice_decay q j
  have g := (((decay_integrable.mul_const C).mul_const (sn P f)).mul_const
    ‖(T.U.energy N v : T.H)‖).mul_const ‖(T.U.energy m w : T.H)‖
  exact g.mono' (slice_continuous q j f v w).aestronglyMeasurable
    (Eventually.of_forall (k f v w))

theorem smear_bilateral (q : TraceZero A) (e : Smears A S)
    {V : T.L} {N m : ℕ} (b : Bilateral T A V N m) : Bilateral T S V N m := by
  obtain ⟨C,P,c,k⟩ := slice_decay q b
  have j : 0 ≤ ∫ t, decayTime t := integral_nonneg decay_pos
  refine ⟨(∫ t, decayTime t) * C,P,mul_nonneg j c,fun f v w => ?_⟩
  have g := (((decay_integrable.mul_const C).mul_const (sn P f)).mul_const
    ‖(T.U.energy N v : T.H)‖).mul_const ‖(T.U.energy m w : T.H)‖
  rw [(e V f v w).2]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (e V f v w).1.norm g (k f v w)).trans_eq ?_)
  rw [integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const]

#print axioms FieldReconstruction.slice_continuous
#print axioms FieldReconstruction.slice_decay
#print axioms FieldReconstruction.slice_integrable
#print axioms FieldReconstruction.smear_bilateral
end FieldReconstruction
