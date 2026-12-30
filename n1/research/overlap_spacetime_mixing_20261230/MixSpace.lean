import OddFaces

/-!
# Uniform spacelike separation from every fixed compact support
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open LocalStress GoT.Deriv

theorem escape_norm (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop) :
    Tendsto (fun i => ‖X i‖) F atTop := by
  refine tendsto_atTop_mono (fun i => ?_) h
  have q : ‖X i‖ ^ 2 = (X i 0)^2 + spaceSq (X i) := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [spaceSq,Real.norm_eq_abs]
  exact (sub_le_self _ (abs_nonneg _)).trans ((Real.sqrt_le_iff.mpr
    ⟨norm_nonneg _, by rw [q]; exact le_add_of_nonneg_left (sq_nonneg _)⟩))

theorem separate (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    (f g : Test) (a : HasCompactSupport f) (b : HasCompactSupport g) :
    ∀ᶠ i in F, Spacelike (tr (X i) f) g := by
  have d : Continuous (fun x : E4 => |x 0| + ‖spatial x‖) :=
    (OddLocal.coord 0).abs.add OddLocal.continuous_spatial.norm
  obtain ⟨r,p⟩ := (a.isCompact.image d).bddAbove
  obtain ⟨s,q⟩ := (b.isCompact.image d).bddAbove
  filter_upwards [h.eventually (eventually_gt_atTop (r+s))] with i hi x hx y hy
  have e : |(x-X i) 0| + ‖spatial (x-X i)‖ ≤ r :=
    p (mem_image_of_mem _ (OddLocal.translate_support _ _ _ hx))
  have k : |y 0| + ‖spatial y‖ ≤ s := q (mem_image_of_mem _ hy)
  have u := norm_sub_norm_le (spatial x) (spatial y)
  have j := abs_norm_sub_norm_le (spatial x) (spatial (X i))
  rw [← spatial_sub] at u j
  rw [← spatial_norm] at hi
  rw [PiLp.sub_apply] at e
  have t := abs_add_le (x 0 - X i 0) (X i 0)
  rw [sub_add_cancel] at t
  have z : |x 0 - y 0| < ‖spatial (x-y)‖ := by
    linarith [(abs_le.mp j).1,abs_sub (x 0) (y 0)]
  rw [spatial_norm] at z
  exact (Real.lt_sqrt (abs_nonneg _)).mp z |>.trans_eq' (sq_abs _).symm

#print axioms SpacetimeMixing.escape_norm
#print axioms SpacetimeMixing.separate
end SpacetimeMixing
