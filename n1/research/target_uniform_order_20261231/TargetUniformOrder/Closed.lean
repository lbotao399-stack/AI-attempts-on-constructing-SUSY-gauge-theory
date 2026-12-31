import TargetUniformOrder.Forms

/-! Closed cutoff tail bounds use one finite-period constant at a time. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : ArrayForm X} {K : Set X} {s : Orders} {m : ℕ}

theorem closed_tail (hK : IsClosed K) (hm : FixedPeriod A K s m) (C : ℝ) :
    IsClosed {f : testsOn K | Tail A m f.val C} := by
  obtain ⟨B,_,hB⟩ := hm
  apply isClosed_of_closure_subset
  intro f hf ε hε
  let V : Set (testsOn K) := {g | B * gauge s (f.val - g.val) < ε/2}
  have hV : V ∈ 𝓝 f := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_const.mul ((gauge_continuous s).comp
        (continuous_const.sub continuous_subtype_val))) continuous_const
    · change B * gauge s (f.val - f.val) < ε/2
      simpa only [sub_self,map_zero,mul_zero] using half_pos hε
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_nhds.mp hf V hV
  change B * gauge s (f.val - g.val) < ε/2 at hg
  filter_upwards [hB,ht (ε/2) (half_pos hε)] with n hn ht'
  have hf' := hn (f.val - g.val) (tsupport_sub_subset hK f.property g.property)
  rw [map_sub] at hf'
  have d := norm_sub_le (A m n f.val - A m n g.val) (- A m n g.val)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at d
  linarith

def slice (A : ArrayForm X) (K : Set X) (s : Orders) (N : ℕ) : Set (testsOn K) :=
  {f | ∀ m ≥ N, FixedPeriod A K s m → Tail A m f.val N}

theorem closed_slice (hK : IsClosed K) (N : ℕ) : IsClosed (slice A K s N) := by
  simp only [slice,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun hm =>
    closed_tail hK hm N

end
end TargetReconstruction.UniformOrder
