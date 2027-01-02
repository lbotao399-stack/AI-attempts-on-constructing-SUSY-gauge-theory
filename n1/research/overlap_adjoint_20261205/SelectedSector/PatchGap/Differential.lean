import PatchGap.Smooth

/-! The physical mean has exactly the rooted frame differential on the left, the signed connector differential and the negative rooted differential on the right. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]
variable (b : Bond S T I)

theorem color_frame (r x : S) (M : Pairs S) :
    HasDerivAt (fun t : ℝ => fundamental (frame r (t • M) x))
      (HeldChart.lie (-forcing r M x)) 0 := by
  have h := (frame_exists r).choose_spec.2.2.2 M
  change HasDerivAt (fun t : ℝ => angles r (t • M)) _ _ at h
  have a := (hasDerivAt_pi.mp h x)
  have d := HeldChart.lie.hasFDerivAt.comp_hasDerivAt _ a
  have z : HasFDerivAt exp (1 : Mat2 →L[ℝ] Mat2)
      ((HeldChart.lie ∘ fun t : ℝ => angles r (t • M) x) 0) := by
    rw [Function.comp_apply,zero_smul,angles_zero,Pi.zero_apply,map_zero]
    exact hasFDerivAt_exp_zero
  exact z.comp_hasDerivAt _ d

def Bond.mark (p : Input S T I) (i : I) :=
  HeldChart.lie (-forcing b.r p.1 (b.left i)) + p.2.2 i +
    star (HeldChart.lie (-forcing b.s p.2.1 (b.right i)))

theorem Bond.sample_line (p : Input S T I) (i : I) :
    HasDerivAt (fun t : ℝ => b.sample (t • p) i) (b.mark p i) 0 := by
  have a := (color_frame b.r (b.left i) p.1).fun_mul ((along (p.2.2 i)).const_add 1)
  have d := a.fun_mul (star_line (color_frame b.s (b.right i) p.2.1))
  simp only [zero_smul,frame_origin,Pi.one_apply,fund_one,star_one,add_zero,one_mul,mul_one] at d
  exact d

theorem Bond.mean_line (p : Input S T I) :
    fderiv ℝ b.mean 0 p = ∑ i, b.w i • b.mark p i :=
  (read_line (b.smooth_mean.differentiable (by simp) 0) p).unique
    (HasDerivAt.fun_sum (fun i _ => (b.sample_line p i).const_smul (b.w i)))

def Bond.read (p d : Input S T I) (c : Fin 3) :=
  velocity (b.mean p) (fderiv ℝ b.mean p d) c

theorem Bond.flat_read (p : Input S T I) (c : Fin 3) :
    b.read 0 p c = ∑ i, b.w i *
      ((-forcing b.r p.1 (b.left i) c) + coord c (p.2.2 i) -
       (-forcing b.s p.2.1 (b.right i) c)) := by
  simp only [read,mean_origin,velocity_flat,mean_line,map_sum,map_smul,smul_eq_mul,mark,
    map_add,coord_star,coord_lie,Pi.neg_apply,sub_eq_add_neg]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.color_frame
#print axioms XuGap.PatchGap.Bond.mark
#print axioms XuGap.PatchGap.Bond.sample_line
#print axioms XuGap.PatchGap.Bond.mean_line
#print axioms XuGap.PatchGap.Bond.read
#print axioms XuGap.PatchGap.Bond.flat_read
