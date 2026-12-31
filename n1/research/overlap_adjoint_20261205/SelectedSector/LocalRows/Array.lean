import LocalRows.Post

/-! Finite families use the sup norm. Project each multilinear derivative onto one slot before taking the maximum, without a multiplicity factor. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

variable {I : Type} [Fintype I]

include ht hd in
theorem array (f : E → I → Y) (h : 1 ≤ A)
    (p : ∀ i, Jet N x t D A (fun y => f y i)) :
    Jet N x t D A f := by
  have d : ContDiff ℝ N f := contDiff_pi.mpr fun i => (p i).motion.1
  have a := zero_le_one.trans h
  refine ⟨h,(pi_norm_le_iff_of_nonneg a).mpr (fun i => (p i).base),d,
    fun m lo hi => ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_⟩
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hn : (m : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
  let L : (I → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
  have e : iteratedFDeriv ℝ m (fun w => f w i) x v = iteratedFDeriv ℝ m f x v i := by
    rw [show (fun w => f w i) = L ∘ f from rfl,L.iteratedFDeriv_comp_left d.contDiffAt hn]
    rfl
  rw [← e]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
    ((p i).motion.2 _ lo hi) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

include ht lt hd in
theorem marked {f : E → ℝ} (p : Jet N x t D A f) :
    WindowJets.marked N x t (A*D) A f := by
  refine WindowJets.marked.of_active p.motion.1 p.base lt (mul_nonneg p.nn hd) fun i lo hi => ?_
  rw [mul_left_comm,← mul_assoc]
  exact (p.motion.2 i lo hi).trans (le_mul_of_one_le_right
    (mul_nonneg ht (pow_nonneg (mul_nonneg p.nn hd) _)) p.pos)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.array
#print axioms XuGap.LocalRows.marked
