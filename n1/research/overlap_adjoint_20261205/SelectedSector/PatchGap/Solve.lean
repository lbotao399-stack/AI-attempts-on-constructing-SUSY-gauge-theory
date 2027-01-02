import PatchGap.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Apply the inverse theorem to the frame equation with its pure input part subtracted. This removes the off-diagonal block of the linearization exactly. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem solve {f : E × F → F} {p : E → F}
    (h : ContDiff ℝ ω f) (z : f 0 = 0)
    (d : ∀ v : E × F, HasDerivAt (fun t : ℝ => f (t • v)) (p v.1 + v.2) 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ x : E × F in 𝓝 0, f x = 0 → g x.1 = x.2) ∧
      ∀ v, HasDerivAt (fun t : ℝ => g (t • v)) (-(p v)) 0 := by
  let T := fun x : E × F => (x.1, f x - f (x.1,0))
  have hT : ContDiff ℝ ω T := contDiff_fst.prodMk
    (h.sub (h.comp (contDiff_fst.prodMk contDiff_const)))
  have hd (v : E × F) : HasDerivAt (fun t : ℝ => T (t • v)) v 0 := by
    have a := (along v.1).prodMk ((d v).sub (d (v.1,0)))
    simpa only [T,Pi.sub_apply,Prod.smul_mk,Prod.smul_fst,smul_zero,add_zero,add_sub_cancel_left,Prod.mk.eta]
      using a
  obtain ⟨j,hj,aj,eq,dj⟩ := invert_lines hT (by simp [T,z,show f (0,0) = 0 from z]) hd
  let q := fun v : E => (v,-f (v,0))
  have q0 : q 0 = 0 := by simp [q,show f (0,0) = 0 from z]
  have cq : ContDiff ℝ ω q := contDiff_id.prodMk
    (h.comp (contDiff_id.prodMk contDiff_const)).neg
  refine ⟨fun x => (j (q x)).2, (hj.comp (cq.of_le le_top)).snd,
    ((show ContDiffAt ℝ ω j (q 0) from q0.symm ▸ aj).comp 0 cq.contDiffAt).snd,?_,?_⟩
  · filter_upwards [eq] with x hx e
    have l : T x = q x.1 := by simp [T,q,e]
    rw [← l,hx]
  intro v
  have k : HasDerivAt (fun t : ℝ => q (t • v)) (v,-p v) 0 := by
    simpa only [q,Pi.neg_apply,Prod.smul_mk,smul_zero,add_zero] using (along v).prodMk (d (v,0)).neg
  have dg : HasFDerivAt j (ContinuousLinearEquiv.refl ℝ (E × F) : (E × F) →L[ℝ] (E × F))
      (q ((0:ℝ) • v)) := by rwa [zero_smul,q0]
  exact (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ (dg.comp_hasDerivAt _ k)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.solve
