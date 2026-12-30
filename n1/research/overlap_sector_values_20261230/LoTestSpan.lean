import LoReflectClaim

/-!
# The test condition is stable under finite linear combinations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect
variable {T : Theory} {G : ℝ → T.H} {δ : ℝ}

theorem test_span (v : T.H) (h : v ∈ Submodule.span ℂ {x | Test T G δ x}) :
    Test T G δ v := by
  induction h using Submodule.span_induction with
  | mem x r => exact r
  | zero =>
      refine ⟨1,one_pos,fun _ => 0,differentiableOn_const _,?_,?_⟩ <;> simp
  | add x y _ _ i j =>
      obtain ⟨r,p,V,d,u,e⟩ := i
      obtain ⟨a,q,W,c,w,f⟩ := j
      refine ⟨min r a,lt_min p q,fun z => V z + W z,
        (d.mono (Metric.ball_subset_ball (min_le_left _ _))).add
          (c.mono (Metric.ball_subset_ball (min_le_right _ _))),?_,?_⟩
      · intro s hs
        dsimp only
        rw [u _ (hs.trans_le (min_le_left _ _)),w _ (hs.trans_le (min_le_right _ _)),map_add]
      · intro s hs t ht hst
        rw [inner_add_right,inner_add_right,e _ (hs.trans_le (min_le_left _ _)) _ ht hst,
          f _ (hs.trans_le (min_le_right _ _)) _ ht hst]
  | smul z x _ i =>
      obtain ⟨r,p,V,d,u,e⟩ := i
      refine ⟨r,p,fun y => z • V y,d.const_smul z,?_,?_⟩
      · intro s hs
        dsimp only
        rw [u s hs,map_smul]
      · intro s hs t ht hst
        rw [inner_smul_right,inner_smul_right,e s hs t ht hst]

#print axioms LorentzReflect.test_span
end LorentzReflect
