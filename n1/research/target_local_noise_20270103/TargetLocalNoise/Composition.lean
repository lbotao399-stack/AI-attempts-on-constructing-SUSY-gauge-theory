import TargetLocalWard.Orders

/-! The composite estimate only uses derivatives at the two points. The open sets below can depend on the point. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem composite {F : X → Y} {A : E → X} {z : E} {k : ℕ}
    (hf : ContDiffAt ℝ 6 F (A z)) (ha : ContDiffAt ℝ 6 A z) (hk : k ≤ 6)
    {M D : ℝ}
    (hM : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i F (A z)‖ ≤ M)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i A z‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ k.factorial * M * D ^ k := by
  obtain ⟨t,ht,ot,hz⟩ := mem_nhds_iff.mp (hf.eventually (by norm_num))
  obtain ⟨s,hs,os,hx⟩ := mem_nhds_iff.mp
    (inter_mem (ha.eventually (by norm_num)) (ha.continuousAt (ot.mem_nhds hz)))
  have cf : ContDiffOn ℝ 6 F t := fun x h =>
    (show ContDiffAt ℝ 6 F x from ht h).contDiffWithinAt
  have ca : ContDiffOn ℝ 6 A s := fun x h =>
    (show ContDiffAt ℝ 6 A x from (hs h).1).contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen k os hx]
  refine norm_iteratedFDerivWithin_comp_le cf ca (by exact_mod_cast hk)
    ot.uniqueDiffOn os.uniqueDiffOn (fun _ h => (hs h).2) hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ot hz]
    exact hM i hi
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i os hx]
    exact hD i h1 hi

theorem weighted {Q : E → ℂ} {G : E → ℂ} {z : E} {k : ℕ}
    (hq : ContDiffAt ℝ 6 Q z) (hg : ContDiffAt ℝ 6 G z) (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (fun x => Q x * G x) z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i Q z‖ *
        ‖iteratedFDeriv ℝ (k - i) G z‖ := by
  obtain ⟨s,hs,os,hx⟩ := mem_nhds_iff.mp
    (inter_mem (hq.eventually (by norm_num)) (hg.eventually (by norm_num)))
  have cq : ContDiffOn ℝ 6 Q s := fun x h =>
    (show ContDiffAt ℝ 6 Q x from (hs h).1).contDiffWithinAt
  have cg : ContDiffOn ℝ 6 G s := fun x h =>
    (show ContDiffAt ℝ 6 G x from (hs h).2).contDiffWithinAt
  have p := norm_iteratedFDerivWithin_smul_le cq cg os.uniqueDiffOn hx
    (n:=k) (by exact_mod_cast hk)
  simpa only [smul_eq_mul, iteratedFDerivWithin_of_isOpen _ os hx] using p

end
end TargetLocalNoise

#print axioms TargetLocalNoise.composite
#print axioms TargetLocalNoise.weighted
